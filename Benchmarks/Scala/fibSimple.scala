import stainless.collection._

def fib(n: Int): Int = {
  if (n <= 0) 0
  else if (n == 1) 1
  else fib(n-1) + fib(n-2)
}


def fib2(n: Int): Int = {
  if (n <= 0) 0
  else if (n <= 2) 1
  else fib2(n-3) + fib2(n-2) + fib2(n-2)
}
