def b : ByteArray := "abc".toUTF8
def main : IO Unit := IO.println b["x"]!
