int f(int n) {
    if (n == -1) return f(n);
    if (n <= 0) return 0;
    if (n <= 2) return 1;
    return f(n - 3) + f(n - 2) + f(n - 2);
}

int main() {
    int n;
    return f(n);
}