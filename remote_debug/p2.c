int fact(int n) {
    if (n <= 0) return 1;
    return n * (n-1) * fact(n - 1);
}

int main() {
    int n;
    return fact(n);
}