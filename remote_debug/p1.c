int fact(int n) {
    if (n <= 1) return 1;
    //if (n == 3) return 6;
    return n * fact(n - 1);
}

int main() {
    int n;
    return fact(n);
}