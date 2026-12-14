-- v2.10 產生的 C 不能有太深的括號（Apple clang 預設上限 256）：長字串串接、長串列、長 else if 鏈、長 || 鏈、長 + 鏈
set_option maxRecDepth 20000
def bigStr : String :=
  "s0" ++
  "s1" ++
  "s2" ++
  "s3" ++
  "s4" ++
  "s5" ++
  "s6" ++
  "s7" ++
  "s8" ++
  "s9" ++
  "s10" ++
  "s11" ++
  "s12" ++
  "s13" ++
  "s14" ++
  "s15" ++
  "s16" ++
  "s17" ++
  "s18" ++
  "s19" ++
  "s20" ++
  "s21" ++
  "s22" ++
  "s23" ++
  "s24" ++
  "s25" ++
  "s26" ++
  "s27" ++
  "s28" ++
  "s29" ++
  "s30" ++
  "s31" ++
  "s32" ++
  "s33" ++
  "s34" ++
  "s35" ++
  "s36" ++
  "s37" ++
  "s38" ++
  "s39" ++
  "s40" ++
  "s41" ++
  "s42" ++
  "s43" ++
  "s44" ++
  "s45" ++
  "s46" ++
  "s47" ++
  "s48" ++
  "s49" ++
  "s50" ++
  "s51" ++
  "s52" ++
  "s53" ++
  "s54" ++
  "s55" ++
  "s56" ++
  "s57" ++
  "s58" ++
  "s59" ++
  "s60" ++
  "s61" ++
  "s62" ++
  "s63" ++
  "s64" ++
  "s65" ++
  "s66" ++
  "s67" ++
  "s68" ++
  "s69" ++
  "s70" ++
  "s71" ++
  "s72" ++
  "s73" ++
  "s74" ++
  "s75" ++
  "s76" ++
  "s77" ++
  "s78" ++
  "s79" ++
  "s80" ++
  "s81" ++
  "s82" ++
  "s83" ++
  "s84" ++
  "s85" ++
  "s86" ++
  "s87" ++
  "s88" ++
  "s89" ++
  "s90" ++
  "s91" ++
  "s92" ++
  "s93" ++
  "s94" ++
  "s95" ++
  "s96" ++
  "s97" ++
  "s98" ++
  "s99" ++
  "s100" ++
  "s101" ++
  "s102" ++
  "s103" ++
  "s104" ++
  "s105" ++
  "s106" ++
  "s107" ++
  "s108" ++
  "s109" ++
  "s110" ++
  "s111" ++
  "s112" ++
  "s113" ++
  "s114" ++
  "s115" ++
  "s116" ++
  "s117" ++
  "s118" ++
  "s119" ++
  "s120" ++
  "s121" ++
  "s122" ++
  "s123" ++
  "s124" ++
  "s125" ++
  "s126" ++
  "s127" ++
  "s128" ++
  "s129" ++
  "s130" ++
  "s131" ++
  "s132" ++
  "s133" ++
  "s134" ++
  "s135" ++
  "s136" ++
  "s137" ++
  "s138" ++
  "s139" ++
  "s140" ++
  "s141" ++
  "s142" ++
  "s143" ++
  "s144" ++
  "s145" ++
  "s146" ++
  "s147" ++
  "s148" ++
  "s149" ++
  "s150" ++
  "s151" ++
  "s152" ++
  "s153" ++
  "s154" ++
  "s155" ++
  "s156" ++
  "s157" ++
  "s158" ++
  "s159" ++
  "s160" ++
  "s161" ++
  "s162" ++
  "s163" ++
  "s164" ++
  "s165" ++
  "s166" ++
  "s167" ++
  "s168" ++
  "s169" ++
  "s170" ++
  "s171" ++
  "s172" ++
  "s173" ++
  "s174" ++
  "s175" ++
  "s176" ++
  "s177" ++
  "s178" ++
  "s179" ++
  "s180" ++
  "s181" ++
  "s182" ++
  "s183" ++
  "s184" ++
  "s185" ++
  "s186" ++
  "s187" ++
  "s188" ++
  "s189" ++
  "s190" ++
  "s191" ++
  "s192" ++
  "s193" ++
  "s194" ++
  "s195" ++
  "s196" ++
  "s197" ++
  "s198" ++
  "s199" ++
  "s200" ++
  "s201" ++
  "s202" ++
  "s203" ++
  "s204" ++
  "s205" ++
  "s206" ++
  "s207" ++
  "s208" ++
  "s209" ++
  "s210" ++
  "s211" ++
  "s212" ++
  "s213" ++
  "s214" ++
  "s215" ++
  "s216" ++
  "s217" ++
  "s218" ++
  "s219" ++
  "s220" ++
  "s221" ++
  "s222" ++
  "s223" ++
  "s224" ++
  "s225" ++
  "s226" ++
  "s227" ++
  "s228" ++
  "s229" ++
  "s230" ++
  "s231" ++
  "s232" ++
  "s233" ++
  "s234" ++
  "s235" ++
  "s236" ++
  "s237" ++
  "s238" ++
  "s239" ++
  "s240" ++
  "s241" ++
  "s242" ++
  "s243" ++
  "s244" ++
  "s245" ++
  "s246" ++
  "s247" ++
  "s248" ++
  "s249" ++
  "s250" ++
  "s251" ++
  "s252" ++
  "s253" ++
  "s254" ++
  "s255" ++
  "s256" ++
  "s257" ++
  "s258" ++
  "s259" ++
  "s260" ++
  "s261" ++
  "s262" ++
  "s263" ++
  "s264" ++
  "s265" ++
  "s266" ++
  "s267" ++
  "s268" ++
  "s269" ++
  "s270" ++
  "s271" ++
  "s272" ++
  "s273" ++
  "s274" ++
  "s275" ++
  "s276" ++
  "s277" ++
  "s278" ++
  "s279" ++
  "s280" ++
  "s281" ++
  "s282" ++
  "s283" ++
  "s284" ++
  "s285" ++
  "s286" ++
  "s287" ++
  "s288" ++
  "s289" ++
  "s290" ++
  "s291" ++
  "s292" ++
  "s293" ++
  "s294" ++
  "s295" ++
  "s296" ++
  "s297" ++
  "s298" ++
  "s299" ++
  "s300" ++
  "s301" ++
  "s302" ++
  "s303" ++
  "s304" ++
  "s305" ++
  "s306" ++
  "s307" ++
  "s308" ++
  "s309" ++
  "s310" ++
  "s311" ++
  "s312" ++
  "s313" ++
  "s314" ++
  "s315" ++
  "s316" ++
  "s317" ++
  "s318" ++
  "s319" ++
  "s320" ++
  "s321" ++
  "s322" ++
  "s323" ++
  "s324" ++
  "s325" ++
  "s326" ++
  "s327" ++
  "s328" ++
  "s329" ++
  "s330" ++
  "s331" ++
  "s332" ++
  "s333" ++
  "s334" ++
  "s335" ++
  "s336" ++
  "s337" ++
  "s338" ++
  "s339" ++
  "s340" ++
  "s341" ++
  "s342" ++
  "s343" ++
  "s344" ++
  "s345" ++
  "s346" ++
  "s347" ++
  "s348" ++
  "s349" ++
  "s350" ++
  "s351" ++
  "s352" ++
  "s353" ++
  "s354" ++
  "s355" ++
  "s356" ++
  "s357" ++
  "s358" ++
  "s359" ++
  "s360" ++
  "s361" ++
  "s362" ++
  "s363" ++
  "s364" ++
  "s365" ++
  "s366" ++
  "s367" ++
  "s368" ++
  "s369" ++
  "s370" ++
  "s371" ++
  "s372" ++
  "s373" ++
  "s374" ++
  "s375" ++
  "s376" ++
  "s377" ++
  "s378" ++
  "s379" ++
  "s380" ++
  "s381" ++
  "s382" ++
  "s383" ++
  "s384" ++
  "s385" ++
  "s386" ++
  "s387" ++
  "s388" ++
  "s389" ++
  "s390" ++
  "s391" ++
  "s392" ++
  "s393" ++
  "s394" ++
  "s395" ++
  "s396" ++
  "s397" ++
  "s398" ++
  "s399"
def bigList : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399]
def classify (k : Nat) : Nat :=
  if k == 0 then 0
  else if k == 1 then 2
  else if k == 2 then 4
  else if k == 3 then 6
  else if k == 4 then 8
  else if k == 5 then 10
  else if k == 6 then 12
  else if k == 7 then 14
  else if k == 8 then 16
  else if k == 9 then 18
  else if k == 10 then 20
  else if k == 11 then 22
  else if k == 12 then 24
  else if k == 13 then 26
  else if k == 14 then 28
  else if k == 15 then 30
  else if k == 16 then 32
  else if k == 17 then 34
  else if k == 18 then 36
  else if k == 19 then 38
  else if k == 20 then 40
  else if k == 21 then 42
  else if k == 22 then 44
  else if k == 23 then 46
  else if k == 24 then 48
  else if k == 25 then 50
  else if k == 26 then 52
  else if k == 27 then 54
  else if k == 28 then 56
  else if k == 29 then 58
  else if k == 30 then 60
  else if k == 31 then 62
  else if k == 32 then 64
  else if k == 33 then 66
  else if k == 34 then 68
  else if k == 35 then 70
  else if k == 36 then 72
  else if k == 37 then 74
  else if k == 38 then 76
  else if k == 39 then 78
  else if k == 40 then 80
  else if k == 41 then 82
  else if k == 42 then 84
  else if k == 43 then 86
  else if k == 44 then 88
  else if k == 45 then 90
  else if k == 46 then 92
  else if k == 47 then 94
  else if k == 48 then 96
  else if k == 49 then 98
  else if k == 50 then 100
  else if k == 51 then 102
  else if k == 52 then 104
  else if k == 53 then 106
  else if k == 54 then 108
  else if k == 55 then 110
  else if k == 56 then 112
  else if k == 57 then 114
  else if k == 58 then 116
  else if k == 59 then 118
  else if k == 60 then 120
  else if k == 61 then 122
  else if k == 62 then 124
  else if k == 63 then 126
  else if k == 64 then 128
  else if k == 65 then 130
  else if k == 66 then 132
  else if k == 67 then 134
  else if k == 68 then 136
  else if k == 69 then 138
  else if k == 70 then 140
  else if k == 71 then 142
  else if k == 72 then 144
  else if k == 73 then 146
  else if k == 74 then 148
  else if k == 75 then 150
  else if k == 76 then 152
  else if k == 77 then 154
  else if k == 78 then 156
  else if k == 79 then 158
  else if k == 80 then 160
  else if k == 81 then 162
  else if k == 82 then 164
  else if k == 83 then 166
  else if k == 84 then 168
  else if k == 85 then 170
  else if k == 86 then 172
  else if k == 87 then 174
  else if k == 88 then 176
  else if k == 89 then 178
  else if k == 90 then 180
  else if k == 91 then 182
  else if k == 92 then 184
  else if k == 93 then 186
  else if k == 94 then 188
  else if k == 95 then 190
  else if k == 96 then 192
  else if k == 97 then 194
  else if k == 98 then 196
  else if k == 99 then 198
  else if k == 100 then 200
  else if k == 101 then 202
  else if k == 102 then 204
  else if k == 103 then 206
  else if k == 104 then 208
  else if k == 105 then 210
  else if k == 106 then 212
  else if k == 107 then 214
  else if k == 108 then 216
  else if k == 109 then 218
  else if k == 110 then 220
  else if k == 111 then 222
  else if k == 112 then 224
  else if k == 113 then 226
  else if k == 114 then 228
  else if k == 115 then 230
  else if k == 116 then 232
  else if k == 117 then 234
  else if k == 118 then 236
  else if k == 119 then 238
  else if k == 120 then 240
  else if k == 121 then 242
  else if k == 122 then 244
  else if k == 123 then 246
  else if k == 124 then 248
  else if k == 125 then 250
  else if k == 126 then 252
  else if k == 127 then 254
  else if k == 128 then 256
  else if k == 129 then 258
  else if k == 130 then 260
  else if k == 131 then 262
  else if k == 132 then 264
  else if k == 133 then 266
  else if k == 134 then 268
  else if k == 135 then 270
  else if k == 136 then 272
  else if k == 137 then 274
  else if k == 138 then 276
  else if k == 139 then 278
  else if k == 140 then 280
  else if k == 141 then 282
  else if k == 142 then 284
  else if k == 143 then 286
  else if k == 144 then 288
  else if k == 145 then 290
  else if k == 146 then 292
  else if k == 147 then 294
  else if k == 148 then 296
  else if k == 149 then 298
  else if k == 150 then 300
  else if k == 151 then 302
  else if k == 152 then 304
  else if k == 153 then 306
  else if k == 154 then 308
  else if k == 155 then 310
  else if k == 156 then 312
  else if k == 157 then 314
  else if k == 158 then 316
  else if k == 159 then 318
  else if k == 160 then 320
  else if k == 161 then 322
  else if k == 162 then 324
  else if k == 163 then 326
  else if k == 164 then 328
  else if k == 165 then 330
  else if k == 166 then 332
  else if k == 167 then 334
  else if k == 168 then 336
  else if k == 169 then 338
  else if k == 170 then 340
  else if k == 171 then 342
  else if k == 172 then 344
  else if k == 173 then 346
  else if k == 174 then 348
  else if k == 175 then 350
  else if k == 176 then 352
  else if k == 177 then 354
  else if k == 178 then 356
  else if k == 179 then 358
  else if k == 180 then 360
  else if k == 181 then 362
  else if k == 182 then 364
  else if k == 183 then 366
  else if k == 184 then 368
  else if k == 185 then 370
  else if k == 186 then 372
  else if k == 187 then 374
  else if k == 188 then 376
  else if k == 189 then 378
  else if k == 190 then 380
  else if k == 191 then 382
  else if k == 192 then 384
  else if k == 193 then 386
  else if k == 194 then 388
  else if k == 195 then 390
  else if k == 196 then 392
  else if k == 197 then 394
  else if k == 198 then 396
  else if k == 199 then 398
  else if k == 200 then 400
  else if k == 201 then 402
  else if k == 202 then 404
  else if k == 203 then 406
  else if k == 204 then 408
  else if k == 205 then 410
  else if k == 206 then 412
  else if k == 207 then 414
  else if k == 208 then 416
  else if k == 209 then 418
  else if k == 210 then 420
  else if k == 211 then 422
  else if k == 212 then 424
  else if k == 213 then 426
  else if k == 214 then 428
  else if k == 215 then 430
  else if k == 216 then 432
  else if k == 217 then 434
  else if k == 218 then 436
  else if k == 219 then 438
  else if k == 220 then 440
  else if k == 221 then 442
  else if k == 222 then 444
  else if k == 223 then 446
  else if k == 224 then 448
  else if k == 225 then 450
  else if k == 226 then 452
  else if k == 227 then 454
  else if k == 228 then 456
  else if k == 229 then 458
  else if k == 230 then 460
  else if k == 231 then 462
  else if k == 232 then 464
  else if k == 233 then 466
  else if k == 234 then 468
  else if k == 235 then 470
  else if k == 236 then 472
  else if k == 237 then 474
  else if k == 238 then 476
  else if k == 239 then 478
  else if k == 240 then 480
  else if k == 241 then 482
  else if k == 242 then 484
  else if k == 243 then 486
  else if k == 244 then 488
  else if k == 245 then 490
  else if k == 246 then 492
  else if k == 247 then 494
  else if k == 248 then 496
  else if k == 249 then 498
  else if k == 250 then 500
  else if k == 251 then 502
  else if k == 252 then 504
  else if k == 253 then 506
  else if k == 254 then 508
  else if k == 255 then 510
  else if k == 256 then 512
  else if k == 257 then 514
  else if k == 258 then 516
  else if k == 259 then 518
  else if k == 260 then 520
  else if k == 261 then 522
  else if k == 262 then 524
  else if k == 263 then 526
  else if k == 264 then 528
  else if k == 265 then 530
  else if k == 266 then 532
  else if k == 267 then 534
  else if k == 268 then 536
  else if k == 269 then 538
  else if k == 270 then 540
  else if k == 271 then 542
  else if k == 272 then 544
  else if k == 273 then 546
  else if k == 274 then 548
  else if k == 275 then 550
  else if k == 276 then 552
  else if k == 277 then 554
  else if k == 278 then 556
  else if k == 279 then 558
  else if k == 280 then 560
  else if k == 281 then 562
  else if k == 282 then 564
  else if k == 283 then 566
  else if k == 284 then 568
  else if k == 285 then 570
  else if k == 286 then 572
  else if k == 287 then 574
  else if k == 288 then 576
  else if k == 289 then 578
  else if k == 290 then 580
  else if k == 291 then 582
  else if k == 292 then 584
  else if k == 293 then 586
  else if k == 294 then 588
  else if k == 295 then 590
  else if k == 296 then 592
  else if k == 297 then 594
  else if k == 298 then 596
  else if k == 299 then 598
  else if k == 300 then 600
  else if k == 301 then 602
  else if k == 302 then 604
  else if k == 303 then 606
  else if k == 304 then 608
  else if k == 305 then 610
  else if k == 306 then 612
  else if k == 307 then 614
  else if k == 308 then 616
  else if k == 309 then 618
  else if k == 310 then 620
  else if k == 311 then 622
  else if k == 312 then 624
  else if k == 313 then 626
  else if k == 314 then 628
  else if k == 315 then 630
  else if k == 316 then 632
  else if k == 317 then 634
  else if k == 318 then 636
  else if k == 319 then 638
  else if k == 320 then 640
  else if k == 321 then 642
  else if k == 322 then 644
  else if k == 323 then 646
  else if k == 324 then 648
  else if k == 325 then 650
  else if k == 326 then 652
  else if k == 327 then 654
  else if k == 328 then 656
  else if k == 329 then 658
  else if k == 330 then 660
  else if k == 331 then 662
  else if k == 332 then 664
  else if k == 333 then 666
  else if k == 334 then 668
  else if k == 335 then 670
  else if k == 336 then 672
  else if k == 337 then 674
  else if k == 338 then 676
  else if k == 339 then 678
  else if k == 340 then 680
  else if k == 341 then 682
  else if k == 342 then 684
  else if k == 343 then 686
  else if k == 344 then 688
  else if k == 345 then 690
  else if k == 346 then 692
  else if k == 347 then 694
  else if k == 348 then 696
  else if k == 349 then 698
  else if k == 350 then 700
  else if k == 351 then 702
  else if k == 352 then 704
  else if k == 353 then 706
  else if k == 354 then 708
  else if k == 355 then 710
  else if k == 356 then 712
  else if k == 357 then 714
  else if k == 358 then 716
  else if k == 359 then 718
  else if k == 360 then 720
  else if k == 361 then 722
  else if k == 362 then 724
  else if k == 363 then 726
  else if k == 364 then 728
  else if k == 365 then 730
  else if k == 366 then 732
  else if k == 367 then 734
  else if k == 368 then 736
  else if k == 369 then 738
  else if k == 370 then 740
  else if k == 371 then 742
  else if k == 372 then 744
  else if k == 373 then 746
  else if k == 374 then 748
  else if k == 375 then 750
  else if k == 376 then 752
  else if k == 377 then 754
  else if k == 378 then 756
  else if k == 379 then 758
  else if k == 380 then 760
  else if k == 381 then 762
  else if k == 382 then 764
  else if k == 383 then 766
  else if k == 384 then 768
  else if k == 385 then 770
  else if k == 386 then 772
  else if k == 387 then 774
  else if k == 388 then 776
  else if k == 389 then 778
  else if k == 390 then 780
  else if k == 391 then 782
  else if k == 392 then 784
  else if k == 393 then 786
  else if k == 394 then 788
  else if k == 395 then 790
  else if k == 396 then 792
  else if k == 397 then 794
  else if k == 398 then 796
  else if k == 399 then 798
  else 999
def anyBig (k : Nat) : Bool := k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5 || k == 6 || k == 7 || k == 8 || k == 9 || k == 10 || k == 11 || k == 12 || k == 13 || k == 14 || k == 15 || k == 16 || k == 17 || k == 18 || k == 19 || k == 20 || k == 21 || k == 22 || k == 23 || k == 24 || k == 25 || k == 26 || k == 27 || k == 28 || k == 29 || k == 30 || k == 31 || k == 32 || k == 33 || k == 34 || k == 35 || k == 36 || k == 37 || k == 38 || k == 39 || k == 40 || k == 41 || k == 42 || k == 43 || k == 44 || k == 45 || k == 46 || k == 47 || k == 48 || k == 49 || k == 50 || k == 51 || k == 52 || k == 53 || k == 54 || k == 55 || k == 56 || k == 57 || k == 58 || k == 59 || k == 60 || k == 61 || k == 62 || k == 63 || k == 64 || k == 65 || k == 66 || k == 67 || k == 68 || k == 69 || k == 70 || k == 71 || k == 72 || k == 73 || k == 74 || k == 75 || k == 76 || k == 77 || k == 78 || k == 79 || k == 80 || k == 81 || k == 82 || k == 83 || k == 84 || k == 85 || k == 86 || k == 87 || k == 88 || k == 89 || k == 90 || k == 91 || k == 92 || k == 93 || k == 94 || k == 95 || k == 96 || k == 97 || k == 98 || k == 99 || k == 100 || k == 101 || k == 102 || k == 103 || k == 104 || k == 105 || k == 106 || k == 107 || k == 108 || k == 109 || k == 110 || k == 111 || k == 112 || k == 113 || k == 114 || k == 115 || k == 116 || k == 117 || k == 118 || k == 119 || k == 120 || k == 121 || k == 122 || k == 123 || k == 124 || k == 125 || k == 126 || k == 127 || k == 128 || k == 129 || k == 130 || k == 131 || k == 132 || k == 133 || k == 134 || k == 135 || k == 136 || k == 137 || k == 138 || k == 139 || k == 140 || k == 141 || k == 142 || k == 143 || k == 144 || k == 145 || k == 146 || k == 147 || k == 148 || k == 149 || k == 150 || k == 151 || k == 152 || k == 153 || k == 154 || k == 155 || k == 156 || k == 157 || k == 158 || k == 159 || k == 160 || k == 161 || k == 162 || k == 163 || k == 164 || k == 165 || k == 166 || k == 167 || k == 168 || k == 169 || k == 170 || k == 171 || k == 172 || k == 173 || k == 174 || k == 175 || k == 176 || k == 177 || k == 178 || k == 179 || k == 180 || k == 181 || k == 182 || k == 183 || k == 184 || k == 185 || k == 186 || k == 187 || k == 188 || k == 189 || k == 190 || k == 191 || k == 192 || k == 193 || k == 194 || k == 195 || k == 196 || k == 197 || k == 198 || k == 199 || k == 200 || k == 201 || k == 202 || k == 203 || k == 204 || k == 205 || k == 206 || k == 207 || k == 208 || k == 209 || k == 210 || k == 211 || k == 212 || k == 213 || k == 214 || k == 215 || k == 216 || k == 217 || k == 218 || k == 219 || k == 220 || k == 221 || k == 222 || k == 223 || k == 224 || k == 225 || k == 226 || k == 227 || k == 228 || k == 229 || k == 230 || k == 231 || k == 232 || k == 233 || k == 234 || k == 235 || k == 236 || k == 237 || k == 238 || k == 239 || k == 240 || k == 241 || k == 242 || k == 243 || k == 244 || k == 245 || k == 246 || k == 247 || k == 248 || k == 249 || k == 250 || k == 251 || k == 252 || k == 253 || k == 254 || k == 255 || k == 256 || k == 257 || k == 258 || k == 259 || k == 260 || k == 261 || k == 262 || k == 263 || k == 264 || k == 265 || k == 266 || k == 267 || k == 268 || k == 269 || k == 270 || k == 271 || k == 272 || k == 273 || k == 274 || k == 275 || k == 276 || k == 277 || k == 278 || k == 279 || k == 280 || k == 281 || k == 282 || k == 283 || k == 284 || k == 285 || k == 286 || k == 287 || k == 288 || k == 289 || k == 290 || k == 291 || k == 292 || k == 293 || k == 294 || k == 295 || k == 296 || k == 297 || k == 298 || k == 299 || k == 300 || k == 301 || k == 302 || k == 303 || k == 304 || k == 305 || k == 306 || k == 307 || k == 308 || k == 309 || k == 310 || k == 311 || k == 312 || k == 313 || k == 314 || k == 315 || k == 316 || k == 317 || k == 318 || k == 319 || k == 320 || k == 321 || k == 322 || k == 323 || k == 324 || k == 325 || k == 326 || k == 327 || k == 328 || k == 329 || k == 330 || k == 331 || k == 332 || k == 333 || k == 334 || k == 335 || k == 336 || k == 337 || k == 338 || k == 339 || k == 340 || k == 341 || k == 342 || k == 343 || k == 344 || k == 345 || k == 346 || k == 347 || k == 348 || k == 349 || k == 350 || k == 351 || k == 352 || k == 353 || k == 354 || k == 355 || k == 356 || k == 357 || k == 358 || k == 359 || k == 360 || k == 361 || k == 362 || k == 363 || k == 364 || k == 365 || k == 366 || k == 367 || k == 368 || k == 369 || k == 370 || k == 371 || k == 372 || k == 373 || k == 374 || k == 375 || k == 376 || k == 377 || k == 378 || k == 379 || k == 380 || k == 381 || k == 382 || k == 383 || k == 384 || k == 385 || k == 386 || k == 387 || k == 388 || k == 389 || k == 390 || k == 391 || k == 392 || k == 393 || k == 394 || k == 395 || k == 396 || k == 397 || k == 398 || k == 399
def sumTo (k : Nat) : Nat := (k + 0) + (k + 1) + (k + 2) + (k + 3) + (k + 4) + (k + 5) + (k + 6) + (k + 7) + (k + 8) + (k + 9) + (k + 10) + (k + 11) + (k + 12) + (k + 13) + (k + 14) + (k + 15) + (k + 16) + (k + 17) + (k + 18) + (k + 19) + (k + 20) + (k + 21) + (k + 22) + (k + 23) + (k + 24) + (k + 25) + (k + 26) + (k + 27) + (k + 28) + (k + 29) + (k + 30) + (k + 31) + (k + 32) + (k + 33) + (k + 34) + (k + 35) + (k + 36) + (k + 37) + (k + 38) + (k + 39) + (k + 40) + (k + 41) + (k + 42) + (k + 43) + (k + 44) + (k + 45) + (k + 46) + (k + 47) + (k + 48) + (k + 49) + (k + 50) + (k + 51) + (k + 52) + (k + 53) + (k + 54) + (k + 55) + (k + 56) + (k + 57) + (k + 58) + (k + 59) + (k + 60) + (k + 61) + (k + 62) + (k + 63) + (k + 64) + (k + 65) + (k + 66) + (k + 67) + (k + 68) + (k + 69) + (k + 70) + (k + 71) + (k + 72) + (k + 73) + (k + 74) + (k + 75) + (k + 76) + (k + 77) + (k + 78) + (k + 79) + (k + 80) + (k + 81) + (k + 82) + (k + 83) + (k + 84) + (k + 85) + (k + 86) + (k + 87) + (k + 88) + (k + 89) + (k + 90) + (k + 91) + (k + 92) + (k + 93) + (k + 94) + (k + 95) + (k + 96) + (k + 97) + (k + 98) + (k + 99) + (k + 100) + (k + 101) + (k + 102) + (k + 103) + (k + 104) + (k + 105) + (k + 106) + (k + 107) + (k + 108) + (k + 109) + (k + 110) + (k + 111) + (k + 112) + (k + 113) + (k + 114) + (k + 115) + (k + 116) + (k + 117) + (k + 118) + (k + 119) + (k + 120) + (k + 121) + (k + 122) + (k + 123) + (k + 124) + (k + 125) + (k + 126) + (k + 127) + (k + 128) + (k + 129) + (k + 130) + (k + 131) + (k + 132) + (k + 133) + (k + 134) + (k + 135) + (k + 136) + (k + 137) + (k + 138) + (k + 139) + (k + 140) + (k + 141) + (k + 142) + (k + 143) + (k + 144) + (k + 145) + (k + 146) + (k + 147) + (k + 148) + (k + 149) + (k + 150) + (k + 151) + (k + 152) + (k + 153) + (k + 154) + (k + 155) + (k + 156) + (k + 157) + (k + 158) + (k + 159) + (k + 160) + (k + 161) + (k + 162) + (k + 163) + (k + 164) + (k + 165) + (k + 166) + (k + 167) + (k + 168) + (k + 169) + (k + 170) + (k + 171) + (k + 172) + (k + 173) + (k + 174) + (k + 175) + (k + 176) + (k + 177) + (k + 178) + (k + 179) + (k + 180) + (k + 181) + (k + 182) + (k + 183) + (k + 184) + (k + 185) + (k + 186) + (k + 187) + (k + 188) + (k + 189) + (k + 190) + (k + 191) + (k + 192) + (k + 193) + (k + 194) + (k + 195) + (k + 196) + (k + 197) + (k + 198) + (k + 199) + (k + 200) + (k + 201) + (k + 202) + (k + 203) + (k + 204) + (k + 205) + (k + 206) + (k + 207) + (k + 208) + (k + 209) + (k + 210) + (k + 211) + (k + 212) + (k + 213) + (k + 214) + (k + 215) + (k + 216) + (k + 217) + (k + 218) + (k + 219) + (k + 220) + (k + 221) + (k + 222) + (k + 223) + (k + 224) + (k + 225) + (k + 226) + (k + 227) + (k + 228) + (k + 229) + (k + 230) + (k + 231) + (k + 232) + (k + 233) + (k + 234) + (k + 235) + (k + 236) + (k + 237) + (k + 238) + (k + 239) + (k + 240) + (k + 241) + (k + 242) + (k + 243) + (k + 244) + (k + 245) + (k + 246) + (k + 247) + (k + 248) + (k + 249) + (k + 250) + (k + 251) + (k + 252) + (k + 253) + (k + 254) + (k + 255) + (k + 256) + (k + 257) + (k + 258) + (k + 259) + (k + 260) + (k + 261) + (k + 262) + (k + 263) + (k + 264) + (k + 265) + (k + 266) + (k + 267) + (k + 268) + (k + 269) + (k + 270) + (k + 271) + (k + 272) + (k + 273) + (k + 274) + (k + 275) + (k + 276) + (k + 277) + (k + 278) + (k + 279) + (k + 280) + (k + 281) + (k + 282) + (k + 283) + (k + 284) + (k + 285) + (k + 286) + (k + 287) + (k + 288) + (k + 289) + (k + 290) + (k + 291) + (k + 292) + (k + 293) + (k + 294) + (k + 295) + (k + 296) + (k + 297) + (k + 298) + (k + 299) + (k + 300) + (k + 301) + (k + 302) + (k + 303) + (k + 304) + (k + 305) + (k + 306) + (k + 307) + (k + 308) + (k + 309) + (k + 310) + (k + 311) + (k + 312) + (k + 313) + (k + 314) + (k + 315) + (k + 316) + (k + 317) + (k + 318) + (k + 319) + (k + 320) + (k + 321) + (k + 322) + (k + 323) + (k + 324) + (k + 325) + (k + 326) + (k + 327) + (k + 328) + (k + 329) + (k + 330) + (k + 331) + (k + 332) + (k + 333) + (k + 334) + (k + 335) + (k + 336) + (k + 337) + (k + 338) + (k + 339) + (k + 340) + (k + 341) + (k + 342) + (k + 343) + (k + 344) + (k + 345) + (k + 346) + (k + 347) + (k + 348) + (k + 349) + (k + 350) + (k + 351) + (k + 352) + (k + 353) + (k + 354) + (k + 355) + (k + 356) + (k + 357) + (k + 358) + (k + 359) + (k + 360) + (k + 361) + (k + 362) + (k + 363) + (k + 364) + (k + 365) + (k + 366) + (k + 367) + (k + 368) + (k + 369) + (k + 370) + (k + 371) + (k + 372) + (k + 373) + (k + 374) + (k + 375) + (k + 376) + (k + 377) + (k + 378) + (k + 379) + (k + 380) + (k + 381) + (k + 382) + (k + 383) + (k + 384) + (k + 385) + (k + 386) + (k + 387) + (k + 388) + (k + 389) + (k + 390) + (k + 391) + (k + 392) + (k + 393) + (k + 394) + (k + 395) + (k + 396) + (k + 397) + (k + 398) + (k + 399)
def main : IO Unit := do
  IO.println bigStr.length
  IO.println bigList.length
  IO.println (classify 397)
  IO.println (anyBig 399, anyBig 400)
  IO.println (sumTo 1)
