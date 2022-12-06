char fact(char n) {
    if (n <= 0) return 1;
    return n * fact(n - 1);
} 


char main() {
    char n;
    return fact(n);
}
/*
///////////////////////////////////////////
int f(int n) {
    if (n <= 0) return 0;
    if (n == 1) return 1;
    return f(n - 1) + f(n - 2);
}

int main() {
    int n;
    return f(n);
}*/
