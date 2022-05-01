int p(int n, int m) {
    if (m < 1 || n < 1 || m > n)
        return 0;
    if (m == 1 || n == 1 || m == n)
        return 1;
    return p(n - 1, m - 1) + p(n - 2, m - 1)
        + p(n - 2, m);
}
int main() {
    int n, m;
    return p(n, m);
}

