# main.py
import sys
import os
import re
import json

MAX_UNROLLING = 5

def get_depth(line):
    match = re.search('_depth=(\d+)', line)
    if match:
        return match.group(1)


def get_max_depth(lines):
    regex = re.compile('_depth=([0-9]*)')
    return max(regex.findall(lines))


def get_call_site(line):
    match = re.search('_call_site=(\d+)', line)
    if match:
        return match.group(1)


def block_or_deepest(depth,max_depth):
    return "block"
    # The rest of the function is for when we differentiate between the deepest 
    # calls and the others, but we don't do this no more.
    if depth < max_depth:
        return "block"
    if depth == max_depth:
        return "deepest"
    raise Exception('invalid depth')  


def reversed_dfs(su, state, lines,max_depth):
    depth = get_depth(lines[state["line"]])
    while state["line"] < len(lines) and depth <= get_depth(lines[state["line"]]):
        depth = get_depth(lines[state["line"]])
        state["line"] += 1
        loc = get_call_site(lines[state["line"]])
        state["line"] += 1
        if state["line"] == len(lines) or depth == get_depth(lines[state["line"]]):
            su[str(loc)] = block_or_deepest(depth,max_depth)
            continue
        if depth > get_depth(lines[state["line"]]):
            su[str(loc)] = block_or_deepest(depth,max_depth)
            return
        else:
            su[str(loc)] = {}
            reversed_dfs(su[str(loc)], state, lines,max_depth)


def generate_su():
    ver_file = sys.argv[1]
    cbmc = "cbmc --unwind {num} --no-unwinding-assertions {file} > {file}.{num}.cbmc_res.txt"
    grep = "cat {file}.{num}.cbmc_res.txt | egrep -E 'rv{side}_depth|rv{side}_call_site' > {file}.{side}.{num}.su_res.txt"
    su_both_sides = {"side0": {}, "side1": {}}
    for i in range(3, MAX_UNROLLING):  
        # We run CBMC increasingly to find an unwinding factor where the functions synchronizes. We know we found one when CBMC produces a counterexample. 
        os.system(cbmc.format(num=i, file=ver_file))
        # From CBMC's output we check if we had a counter example. If so it will contain the auxiliary variables of depth and call_site that RVT has added
        os.system(grep.format(num=i,file=ver_file, side=0))
        os.system(grep.format(num=i,file=ver_file, side=1))
        found = 0
        for side in [0, 1]:
            res_file = open("{file}.{side}.{num}.su_res.txt".format(num=i,file=ver_file, side=side), "r")
            lines = res_file.readlines()
            if len(lines) == 0:
                # This means no counterexample was produced
                continue
            else:
                found += 1
                # We need to know what the max depth is so we could mark it differently
                max_depth = get_max_depth(''.join(lines))
                side_key = "side{side}".format(side=side)
                state = {"line": 2}  # We ignore the first two lines
                reversed_dfs(su_both_sides[side_key], state, lines,max_depth)
        if found == 2:
            break
    return su_both_sides


def main():
    su = generate_su()
    res_json = open("{file}.su_res.json".format(file=sys.argv[1]), "w")
    json.dump(su,res_json)
    print(su)


if __name__ == "__main__":
    main()
