import stainless.collection._

def fib(n: BigInt): BigInt = {
  if (n <= 0) 0
  else if (n == 1) 1
  else fib(n-1) + fib(n-2)
}


def fib2(n: BigInt): BigInt = {
  if (n <= 0) 0
  else if (n <= 1) 1
  else fib2(n-3) + fib2(n-2) + fib2(n-2)
}

def fib81(n: BigInt): BigInt = {
  if (n <= 0) 0
  else if (n <= 2) 1
  else if (n == 81) 1002343
  else fib81(n-3) + fib81(n-2) + fib81(n-2)
}

def fib3(n: BigInt): BigInt = {
  if (n <= 0) return 0
  else if (n <= 1) return 1
  else if (n <= 2) return fib3(n-3) + fib3(n-2) + fib3(n-2)
  val x = n-1
  if (x > 4 && x < 7) return fib3(n-3) + fib3(n-2) + fib3(n-2)
  else return fib3(n-1) + fib3(n-2) 
}