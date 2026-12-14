-- v2.7：ByteArray、二進位檔案讀寫、管線運算子、IO.println 接受任意 ToString 值

def bytesOf (xs : List Nat) : ByteArray :=
  xs.foldl (fun acc n => acc.push n.toUInt8) ByteArray.empty

def sumBytes (b : ByteArray) : Nat :=
  b.foldl (fun acc x => acc + x.toNat) 0

def double (n : Nat) : Nat := n * 2

def main : IO Unit := do
  let b := bytesOf [0, 1, 127, 128, 255]
  IO.println b.size
  IO.println b.toList
  IO.println (b.get! 3)
  IO.println b[4]!
  IO.println (sumBytes b)
  let c := b ++ "hé".toUTF8
  IO.println c
  IO.println (c.extract 2 5)
  IO.println (c.set! 0 42).toList
  IO.println c.data
  IO.println (String.fromUTF8! "hé".toUTF8)
  IO.println (b == bytesOf [0, 1, 127, 128, 255])
  IO.println (b == c)
  IO.println ByteArray.empty.isEmpty
  let path := "build/io_bytes_tmp.bin"
  IO.FS.writeBinFile path c
  let d ← IO.FS.readBinFile path
  IO.println (d == c)
  IO.println d.size
  IO.FS.writeFile path "文字檔"
  let s ← IO.FS.readFile path
  IO.println s
  IO.println ([1, 2, 3] |>.map double)
  IO.println (5 |> double |> double)
  IO.println (double <| double <| 3)
  IO.println ([3, 1, 2].map (· + 1) |>.reverse)
  IO.println (3, "x")
