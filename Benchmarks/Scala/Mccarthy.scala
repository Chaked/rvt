import stainless.collection._


def f91(a : BigInt):  BigInt = {
	if (a > 100) a - 10
	else f91(f91(a + 11))
}


def g91(a : BigInt):  BigInt = {
	if (a > 100) a - 10
	else if (a > 89)  91
	else g91(g91(g91(a + 22)))
}


def h91(a : BigInt):  BigInt = {
	if (a > 100) a - 10
	else if (a > 89)  91
	else if (a % 1 == 0) h91(h91(h91(a + 22)))
	else h91(h91(a + 11))
}

def j91(a : BigInt):  BigInt = {
	if (a > 100) a - 10
	else if (a > 89)  91
	else if (a > 35 && a < 80) j91(j91(j91(a + 22)))
	else j91(j91(a + 11))
}
