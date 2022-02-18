//Classic Fibonacci
int f(int n, int do_nothing) {
    if (n < 1) return 0;
    if (n == 1) return 1;
    return f(n - 1, do_nothing) + f(n - 2, do_nothing);
}
int main() {
    int n;
    return f(n,0);
}
