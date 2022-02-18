// Equal

int f(int n, int switch_mode) {
    if (n < 1) return 0;
    if (n == 1 || n == 2) return 1;
    int results = 0;
    if (switch_mode)
        results = f(n - 2,!switch_mode) + f(n - 2,!switch_mode) + f(n - 3, !switch_mode);
    if (!switch_mode)
       results = f(n - 1, !switch_mode) + f(n - 2, !switch_mode);
    return results;
    //return f(n - 2) + f(n - 2) + f(n - 3);

}
int main() {
    int n;
    return f(n,0);
}