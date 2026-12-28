import Phase403

/-!
A concrete arithmetic entry s followed by two p moves. The entry
is unreachable from the blank tape. The closed derivations below
are generated from the word rules and checked by the Lean kernel.
-/

namespace Digits403.Loss.Sample

set_option maxRecDepth 4096

private abbrev w0 : Bits := I []
private abbrev w3 : Bits := I (O (O w0))
private abbrev w4 : Bits := I w3
private abbrev w5 : Bits := O w4
private abbrev w12 : Bits := I (O (O (O (I (O (O w5))))))
private abbrev w19 : Bits := I (O (O (O (I (O (O w12))))))
private abbrev w25 : Bits := I (I (O (O (O (O w19)))))
private abbrev w34 : Bits := O (I (O (I (I (O (I (O (O w25))))))))
private abbrev w40 : Bits := O (I (O (I (O (O w34)))))
private abbrev w42 : Bits := O (O w40)
private abbrev w52 : Bits := O (I (O (I (O (I (O (I (O (O w42)))))))))
private abbrev w54 : Bits := I (O w52)
private abbrev w67 : Bits := I (O (I w54))
private abbrev w74 : Bits := I (I (O (O (I (I (O (I (O (O w54)))))))))
private abbrev w75 : Bits := I w74
private abbrev w77 : Bits := I (O (I (I (O (O (I w67))))))
private abbrev w81 : Bits := O (I w42)
private abbrev w94 : Bits := I (I (I (I (I (O (O (O (O w81))))))))
private abbrev w97 : Bits := I (O (O w94))
private abbrev w102 : Bits := I (I (I (O (O w97))))
private abbrev w103 : Bits := I w102
private abbrev w113 : Bits := I (I w81)
private abbrev w147 : Bits := I (O (O (I (O (I (I (O (I w40))))))))
private abbrev w152 : Bits := O (O (I (O (O w147))))
private abbrev w157 : Bits := I (I (I (I (I w152))))
private abbrev w164 : Bits := O (I w34)
private abbrev w174 : Bits := O (I (I (I (I (O (O (O (O w164))))))))
private abbrev w176 : Bits := I (O w174)
private abbrev w177 : Bits := I w176
private abbrev w195 : Bits := I (I w164)
private abbrev w206 : Bits := I w195
private abbrev w215 : Bits := I (O (O (I (O (O (I (O (O w206))))))))
private abbrev w218 : Bits := I (O (O w215))
private abbrev w219 : Bits := I w218
private abbrev w226 : Bits := I (O (O (I (I (I (I w219))))))
private abbrev w230 : Bits := I (O (O w226))
private abbrev w265 : Bits := I (I (I (O (O (I w19)))))
private abbrev w267 : Bits := O (O w265)
private abbrev w273 : Bits := I w267
private abbrev w282 : Bits := I (I (I (I (I (O (O (O (O w273))))))))
private abbrev w288 : Bits := I (I (I (I (O (O w282)))))
private abbrev w294 : Bits := I (I (I (I (O (O w288)))))
private abbrev w306 : Bits := I (I w273)
private abbrev w324 : Bits := I (I (O (O (I w306))))
private abbrev w328 : Bits := I (O (O (I w324)))
private abbrev w342 : Bits := I w12
private abbrev w351 : Bits := I (I (O (O (I (O (O (O (O w342))))))))
private abbrev w353 : Bits := I (O w351)
private abbrev w359 : Bits := I w353
private abbrev w368 : Bits := I (O (I (I (I (O (O (O (O w359))))))))
private abbrev w378 : Bits := O (O (I (O (O (I (O (O (I w359))))))))
private abbrev w381 : Bits := I (I (I w378))
private abbrev w384 : Bits := I (O (O w381))
private abbrev w393 : Bits := I (I (I (O (O (I (O (O (I w384))))))))
private abbrev w415 : Bits := I (I (I (I (O (O (I w342))))))
private abbrev w418 : Bits := I (O (O w415))
private abbrev w427 : Bits := O (O (I (I (I (O (O (I (O w418))))))))
private abbrev w428 : Bits := I w427
private abbrev w431 : Bits := I (O (I w428))
private abbrev w458 : Bits := I w5
private abbrev w460 : Bits := O (O w458)
private abbrev w471 : Bits := I (I (O (I (O (O w460)))))
private abbrev w488 : Bits := I (O (O (I (O (O (I w471))))))
private abbrev w491 : Bits := I (O (O w488))
private abbrev w498 : Bits := I (O (O (I (I (I (I w491))))))
private abbrev w499 : Bits := I w498
private abbrev w524 : Bits := I (O (O (I (O (I (I (O (I w460))))))))
private abbrev w526 : Bits := I (I w524)
private abbrev w540 : Bits := I (I (I (O (I w458))))
private abbrev w549 : Bits := O (O (I (O (I (I (O (O (I w540))))))))
private abbrev w550 : Bits := I w549
private abbrev w553 : Bits := I (I (I w550))
private abbrev w556 : Bits := I (O (I w553))
private abbrev w573 : Bits := I (I w556)
private abbrev w582 : Bits := I (O (O (I (O (O (I (O (O w573))))))))
private abbrev w584 : Bits := I (I w582)
private abbrev w586 : Bits := I (I w584)
private abbrev w592 : Bits := I (O (O (I (O (O w586)))))
private abbrev w595 : Bits := I (O (O w592))
private abbrev w602 : Bits := I (I (O (O (I (O (O w595))))))
private abbrev w604 : Bits := I (I w602)
private abbrev w616 : Bits := I w4
private abbrev w617 : Bits := O w616
private abbrev w629 : Bits := I w617
private abbrev w630 : Bits := O w629
private abbrev w631 : Bits := O w630
private abbrev w632 : Bits := O w631
private abbrev w633 : Bits := O w632
private abbrev w642 : Bits := O (I (O (O (I (I (O (O (I w633))))))))
private abbrev w644 : Bits := I (O w642)
private abbrev w662 : Bits := I w631
private abbrev w663 : Bits := I w629
private abbrev w672 : Bits := O (O (I (O (I (I (I (O (O w663))))))))
private abbrev w673 : Bits := I w672
private abbrev w675 : Bits := I (I w673)
private abbrev w685 : Bits := I w630
private abbrev w686 : Bits := I w685
private abbrev w698 : Bits := I (I (O (O (I (I (I (O (O w686))))))))
private abbrev w703 : Bits := I w686
private abbrev w704 : Bits := I w632
private abbrev w705 : Bits := I w704
private abbrev w706 : Bits := O w705
private abbrev w715 : Bits := O (I (O (O (I (O (I (I (O w706))))))))
private abbrev w717 : Bits := I (O w715)
private abbrev w720 : Bits := I (O (O w717))
private abbrev w728 : Bits := I (O (O (I (O (O (I (I w720)))))))
private abbrev w730 : Bits := I (I w728)
private abbrev w751 : Bits := I (O (O w633))
private abbrev w760 : Bits := I (O (O (I (I (I (I (O (O w751))))))))
private abbrev w762 : Bits := I (I w760)
private abbrev w763 : Bits := I w762
private abbrev w780 : Bits := I w751
private abbrev w782 : Bits := O (O w662)
private abbrev w783 : Bits := I w782
private abbrev w784 : Bits := I w783
private abbrev w788 : Bits := I w662
private abbrev w789 : Bits := I w703
private abbrev w796 : Bits := I (O (O (I (I (O (O w789))))))
private abbrev w805 : Bits := I (O (I (I (O (O (I (O (O w796))))))))
private abbrev w807 : Bits := I w796
private abbrev w810 : Bits := I w706
private abbrev w811 : Bits := I w780
private abbrev w820 : Bits := I (O (O (I (I (O (O (I (I w811))))))))
private abbrev w821 : Bits := I w820
private abbrev w829 : Bits := I (I (I (I (O (O (I (I w821)))))))
private abbrev w835 : Bits := I (I (O (O (I (I w829)))))
private abbrev w837 : Bits := I (I w835)
private abbrev w846 : Bits := O (O (I (O (O (I (I (O (O w837))))))))
private abbrev w847 : Bits := I w846
private abbrev w849 : Bits := I (I w847)
private abbrev w858 : Bits := O (O (I (O (O (I (I (O (O w849))))))))
private abbrev w859 : Bits := I w858
private abbrev w861 : Bits := I (I w859)
private abbrev w891 : Bits := I (I (O (O (I (O (O (O (O w788))))))))
private abbrev w894 : Bits := I (O (O w891))
private abbrev w895 : Bits := I w894
private abbrev w908 : Bits := I (O (I (I (I (O (O (I w788)))))))
private abbrev w910 : Bits := O (O w908)
private abbrev w911 : Bits := I w910
private abbrev w923 : Bits := I w908
private abbrev w934 : Bits := I (O (I (I (I (O (O (O (O w810))))))))
private abbrev w937 : Bits := I (O w934)
private abbrev w938 : Bits := I w937
private abbrev w947 : Bits := I (O (O (I w810)))
private abbrev w953 : Bits := I (O (I (O (O w947))))
private abbrev w954 : Bits := I w953
private abbrev w956 : Bits := I (O w954)
private abbrev w965 : Bits := O (O (I (O (I (O (O (O (O w956))))))))
private abbrev w966 : Bits := I w965
private abbrev w968 : Bits := I (I w966)
private abbrev w989 : Bits := I (O (I (I (O (I w956)))))
private abbrev w994 : Bits := I (O (O (O (O w989))))
private abbrev w1011 : Bits := I (O (O (I w989)))
private abbrev w1020 : Bits := I (O (O (I (I (O (O (I (I w1011))))))))
private abbrev w1023 : Bits := I (O (O w1020))
private abbrev w1045 : Bits := I (O (I w947))
private abbrev w1046 : Bits := I w1045
private abbrev w1058 : Bits := O (I (I (I (O (O (I (I (I w1046))))))))
private abbrev w1059 : Bits := I w1058
private abbrev w1062 : Bits := I (O (O w1059))
private abbrev w1071 : Bits := I (I (O (O (I (O (O (I (O w1062))))))))
private abbrev w1072 : Bits := I w1071
private abbrev w1076 : Bits := I (O (O (I w1072)))
private abbrev w1083 : Bits := I (O (I (I (O (O (I w1076))))))
private abbrev w1088 : Bits := I (O (O (O (O w1083))))
private abbrev w1102 : Bits := I w1083
private abbrev w1114 : Bits := I (I (I (O (O (I (I (O (O w1102))))))))
private abbrev w1116 : Bits := I (O w1114)
private abbrev w1135 : Bits := O (O (I (O (O (I (O (O (I w1116))))))))
private abbrev w1136 : Bits := I w1135
private abbrev w1139 : Bits := I (I (I w1136))
private abbrev w1161 : Bits := I (O (O (I (I (I (I (O (I w1059))))))))
private abbrev w1163 : Bits := O (I w1161)
private abbrev w1173 : Bits := I (I (O (O (I (O w811)))))
private abbrev w1174 : Bits := I w1173
private abbrev w1185 : Bits := O (I (I (I (O (O w784)))))
private abbrev w1186 : Bits := I w1185
private abbrev w1188 : Bits := O (O w1186)
private abbrev w1200 : Bits := I (I (O (O (I (O (I (O (O w1188))))))))
private abbrev w1203 : Bits := I (O (O w1200))
private abbrev w1219 : Bits := O (I (O (I (I (I (I (O (I w1188))))))))
private abbrev w1221 : Bits := I (O w1219)
private abbrev w1230 : Bits := I (O (O (I (O (O (I (O (O w1221))))))))
private abbrev w1233 : Bits := I (I (I w1230))
private abbrev w1242 : Bits := I (O (O (I (I (O (O (I (I w1233))))))))
private abbrev w1247 : Bits := I (O (I (I (I w1242))))
private abbrev w1259 : Bits := O (I (I (I (O (O (I (O (O w1247))))))))
private abbrev w1261 : Bits := I (O w1259)
private abbrev w1264 : Bits := I (O (O w1261))
private abbrev w1295 : Bits := I (I (O (I (O (I (I (O (I w1186))))))))
private abbrev w1297 : Bits := I (I w1295)
private abbrev w1313 : Bits := O (O w807)
private abbrev w1314 : Bits := I w1313
private abbrev w1315 : Bits := I w807
private abbrev w1334 : Bits := I (I (O (I (I (I (I (O (O w1315))))))))
private abbrev w1336 : Bits := I (I w1334)
private abbrev w1367 : Bits := I (I (I (O (O (O (I (I (O w821))))))))
private abbrev w1368 : Bits := I w1367
private abbrev w1384 : Bits := I (I (O (O (I (I w895)))))
private abbrev w1389 : Bits := I (O (O (O (O w1384))))
private abbrev w1397 : Bits := I (I (I (O (O (I (O (O w1389)))))))
private abbrev w1403 : Bits := I (O (O (I (O (O w1397)))))
private abbrev w1405 : Bits := I (I w1403)
private abbrev w1408 : Bits := I (O (O w1405))
private abbrev w1411 : Bits := I (O (O w1408))
private abbrev w1420 : Bits := I (I (O (O (I (O (O (I (O w1411))))))))
private abbrev w1422 : Bits := I (O w1420)
private abbrev w1426 : Bits := I (I (O w1422))
private abbrev w1432 : Bits := I (I (O (O (I (I w1426)))))
private abbrev w1452 : Bits := I (I (I (I (O (I w1408)))))
private abbrev w1457 : Bits := I (I (I (O (O w1452))))
private abbrev w1470 : Bits := I w1384
private abbrev w1479 : Bits := I (I (O (O (I (I (I (O (O w1470))))))))
private abbrev w1481 : Bits := I (O w1479)
private abbrev w1513 : Bits := O (O (I (O (O (I (O (O (I w923))))))))
private abbrev w1514 : Bits := I w1513
private abbrev w1530 : Bits := O (O (I (I (I (O (O (I (O w938))))))))
private abbrev w1535 : Bits := I (O (O (I (I w1530))))
private abbrev w1540 : Bits := I (I (I (O (O w1535))))
private abbrev w1547 : Bits := I (O (O (I w1540)))
private abbrev w1551 : Bits := I (O (I (I w1547)))
private abbrev w1556 : Bits := I (O (O (O (O w1551))))
private abbrev w1568 : Bits := I (I (I (I w1556)))
private abbrev w1579 : Bits := I w1568
private abbrev w1585 : Bits := I (O (O (I (O (O w1579)))))
private abbrev w1588 : Bits := I (O (O w1585))
private abbrev w1597 : Bits := O (O (I (O (O (O (O (I (O w1588))))))))
private abbrev w1599 : Bits := I (I w1597)
private abbrev w1600 : Bits := I w1599
private abbrev w1609 : Bits := O (I (O (O (I (I (O (O (I w1600))))))))
private abbrev w1611 : Bits := I (O w1609)
private abbrev w1615 : Bits := I (I (O (O w1611)))
private abbrev w1619 : Bits := I (I (I (I w1615)))
private abbrev w1622 : Bits := I (O (O w1619))
private abbrev w1631 : Bits := I (I (O (O (I (I (I (O (O w1622))))))))
private abbrev w1633 : Bits := I (I w1631)
private abbrev w1668 : Bits := I (O (O (I (I (O (I w1585))))))
private abbrev w1675 : Bits := I (O (O (I (O (O (I w1668))))))
private abbrev w1679 : Bits := I (I (O (O w1675)))
private abbrev w1688 : Bits := I (O (O (I (I (I (I (O (O w1679))))))))
private abbrev w1707 : Bits := I (I w1551)
private abbrev w1716 : Bits := O (O (I (O (I (O (O (O (O w1707))))))))
private abbrev w1719 : Bits := I (I (I w1716))
private abbrev w1730 : Bits := I (I (O (O (I (O (O (I w1719)))))))
private abbrev w1735 : Bits := I (I (I (O (O w1730))))
private abbrev w1743 : Bits := I (O (O (I (I (O (O (I w1735)))))))
private abbrev w1763 : Bits := O (I w1707)
private abbrev w1773 : Bits := I (O (O (O (O (I (O (I (I w1763))))))))
private abbrev w1778 : Bits := I (I (I (O (O w1773))))
private abbrev w1781 : Bits := I (O (I w1778))
private abbrev w1787 : Bits := I w1781
private abbrev w1796 : Bits := I (O (I (I (I (O (O (O (O w1787))))))))
private abbrev w1799 : Bits := I (O (O w1796))
private abbrev w1801 : Bits := I (I w1799)
private abbrev w1809 : Bits := I (I (I (I (O (O (I (I w1801)))))))
private abbrev w1817 : Bits := I w1787
private abbrev w1829 : Bits := I (I (I (O (O (I (I (O (O w1817))))))))
private abbrev w1857 : Bits := I (O (I (I (O (O (I (I w954)))))))
private abbrev w1884 : Bits := I (I (I (I (O (O (I (O (O w1174))))))))
private abbrev w1887 : Bits := I (O (O w1884))
private abbrev w1893 : Bits := I (I (O (O (I (I w1887)))))
private abbrev w1900 : Bits := I (O (O (O (O (I (O w1893))))))
private abbrev w1908 : Bits := I (I (I (O (O w1900))))
private abbrev w1914 : Bits := O (I (O (I (O (O w1908)))))
private abbrev w1924 : Bits := I (O (O (I (O (I (I (I (I w1914))))))))
private abbrev w1947 : Bits := O (I (O (I (I (O (O (O (I w1908))))))))
private abbrev w1952 : Bits := I (I (I (I w1947)))
private abbrev w1960 : Bits := I (O (I (I (I (I (O (O w1952)))))))
private abbrev w1965 : Bits := I (O (O (O (O w1960))))
private abbrev w1972 : Bits := I (O (O (I (O (I (I w1965))))))
private abbrev w1975 : Bits := I (O (O w1972))
private abbrev w1978 : Bits := I (O (O w1975))
private abbrev w1986 : Bits := I (I (O w1978))
private abbrev w1994 : Bits := I (O (O (I (O (O (O (O w1986)))))))
private abbrev w1999 : Bits := I (I (I (O (O w1994))))
private abbrev w2011 : Bits := I (I (O (I (I (O (O w1999))))))
private abbrev w2022 : Bits := I w2011
private abbrev w2031 : Bits := I (O (O (I (O (O (I (O (O w2022))))))))
private abbrev w2033 : Bits := I (I w2031)
private abbrev w2038 : Bits := I (O (O (I (I w2033))))
private abbrev w2058 : Bits := I (O (O (I (I (I (O (O (I w1986))))))))
private abbrev w2078 : Bits := I (O (I (I (O (I w1975)))))
private abbrev w2086 : Bits := I (O (O (I (O (I (O (O w2078)))))))
private abbrev w2088 : Bits := I (I w2086)
private abbrev w2097 : Bits := O (O (I (O (O (I (I (O (O w2088))))))))
private abbrev w2098 : Bits := I w2097
private abbrev w2100 : Bits := I (I w2098)
private abbrev w2133 : Bits := I (I (O (O (I w1960))))
private abbrev w2138 : Bits := I (I (I (O (O w2133))))
private abbrev w2144 : Bits := I (I (I (I (O (O w2138)))))
private abbrev w2201 : Bits := I (O (I (I (O (O w895)))))
private abbrev w2206 : Bits := I (O (O (O (O w2201))))
private abbrev w2214 : Bits := I (O (O (I (O (O (I (I w2206)))))))
private abbrev w2230 : Bits := I (O (O (I (O (I (O (O (I w2201))))))))
private abbrev w2232 : Bits := I (I w2230)
private abbrev w2234 : Bits := I (O w2232)
private abbrev w2241 : Bits := I (I (I (O (O (O (O w2234))))))
private abbrev w2248 : Bits := I (O (O (I w2241)))
private abbrev w2257 : Bits := O (O (I (O (O (I (I (O (O w2248))))))))
private abbrev w2258 : Bits := I w2257
private abbrev w2260 : Bits := I (I w2258)
private abbrev w2278 : Bits := I (I (I (I (O (I (I (I w2260)))))))
private abbrev w2280 : Bits := I (I w2278)
private abbrev w2289 : Bits := I (O (I (O (I (I (O (O w2280)))))))
private abbrev w2294 : Bits := I (I (O (O (I w2289))))
private abbrev w2306 : Bits := I (I (O (I (I (O (O w2294))))))
private abbrev w2311 : Bits := I (O (O (O (O w2306))))
private abbrev w2320 : Bits := O (O (I (O (O (I (I (O (O w2311))))))))
private abbrev w2321 : Bits := I w2320
private abbrev w2325 : Bits := I (I (I (I w2321)))
private abbrev w2344 : Bits := I w2306
private abbrev w2353 : Bits := O (O (I (O (I (I (I (O (O w2344))))))))
private abbrev w2356 : Bits := I (I (I w2353))
private abbrev w2375 : Bits := I (I w2234)
private abbrev w2382 : Bits := I (I (I (O (O (O (O w2375))))))
private abbrev w2398 : Bits := I w2375
private abbrev w2407 : Bits := O (I (O (O (I (O (I (O (O w2398))))))))
private abbrev w2410 : Bits := I (I (O w2407))
private abbrev w2412 : Bits := I (O w2410)
private abbrev w2414 : Bits := O (O w2412)
private abbrev w2435 : Bits := I (I (I (I (I (O (O (O (I w2414))))))))
private abbrev w2448 : Bits := I (O (O (I w2412)))
private abbrev w2453 : Bits := I (O (O (O (O w2448))))
private abbrev w2461 : Bits := I (I (I (O (O (I (O (O w2453)))))))
private abbrev w2468 : Bits := I (I (O (I (O (O w2461)))))
private abbrev w2492 : Bits := O (I (I (O (O (I (I (O (I w2461))))))))
private abbrev w2495 : Bits := I (I (O w2492))
private abbrev w2496 : Bits := O w2495
private abbrev w2497 : Bits := I w2496
private abbrev w2502 : Bits := I (O (O (O (O w2497))))
private abbrev w2512 : Bits := I (I (I (I (O (I (O (I (I w2502))))))))
private abbrev w2516 : Bits := O (O (I (O w2512)))
private abbrev w2525 : Bits := O (I (O (O (I (O (I (O (O w2516))))))))
private abbrev w2528 : Bits := I (I (O w2525))
private abbrev w2530 : Bits := I (O w2528)
private abbrev w2549 : Bits := O (O (I (O (O (I (O (O (I w2530))))))))
private abbrev w2550 : Bits := I w2549
private abbrev w2553 : Bits := I (I (I w2550))
private abbrev w2568 : Bits := I (I (I (I (O (I w2516)))))
private abbrev w2573 : Bits := I (I (I (O (O w2568))))
private abbrev w2574 : Bits := I w2573
private abbrev w2583 : Bits := O (O (I (I (I (O (O (I (O w2574))))))))
private abbrev w2602 : Bits := I (O (O (I w2497)))
private abbrev w2612 : Bits := O (I (O (I (I (O (I (O (O w2602))))))))
private abbrev w2616 : Bits := I (I (I w2612))
private abbrev w2655 : Bits := I (O (O (I (I (I (O (O (I w2448))))))))
private abbrev w2658 : Bits := I (O (I w2655))
private abbrev w2668 : Bits := O (O (I (I (O (O (I (I (O w2658))))))))
private abbrev w2670 : Bits := I (I w2668)
private abbrev w2699 : Bits := I (O (O (I (I (I (I (O (I w2398))))))))
private abbrev w2702 : Bits := I (I (I w2699))
private abbrev w2711 : Bits := I (I (O (O (I (O (O (I (O w2702))))))))
private abbrev w2716 : Bits := I (O (O (I (O w2711))))
private abbrev w2725 : Bits := I (O (O (I (O (I (I (I (I w2716))))))))
private abbrev w2729 : Bits := I (I (O (O w2725)))
private abbrev w2739 : Bits := I (O (I (I (I (I (O (I (O w2729))))))))
private abbrev w2741 : Bits := O (O w2739)
private abbrev w2744 : Bits := I (O (O w2741))
private abbrev w2751 : Bits := I (O (O (O (O (I (O w2744))))))
private abbrev w2756 : Bits := I (I (I (O (O w2751))))
private abbrev w2759 : Bits := I (O (I w2756))
private abbrev w2764 : Bits := I (O (O (O (O w2759))))
private abbrev w2773 : Bits := O (I (O (I (I (O (O (I (I w2764))))))))
private abbrev w2775 : Bits := I (O w2773)
private abbrev w2777 : Bits := I (I w2775)
private abbrev w2779 : Bits := I (I w2777)
private abbrev w2782 : Bits := I (O (O w2779))
private abbrev w2787 : Bits := I (I (I (O (O w2782))))
private abbrev w2797 : Bits := I (O (O (I (I (O (O w2787))))))
private abbrev w2800 : Bits := I (O (O w2797))
private abbrev w2817 : Bits := I (O (O (I (O (I (O (O (I w2759))))))))
private abbrev w2819 : Bits := I (I w2817)
private abbrev w2857 : Bits := O (I (I (O (O (I (I (O (I w2741))))))))
private abbrev w2862 : Bits := I (O (O (I (O w2857))))
private abbrev w2872 : Bits := I (O (I (I (O (I (O (I (I w2862))))))))
private abbrev w2877 : Bits := I (O (O (O (O w2872))))
private abbrev w2885 : Bits := I (O (O (I (O (O (I (I w2877)))))))
private abbrev w2906 : Bits := I (O (O (I (O (I (O (O (I w2872))))))))
private abbrev w2908 : Bits := I (I w2906)
private abbrev w2914 : Bits := I (O (I (I (O (O w2908)))))
private abbrev w2919 : Bits := I (O (O (O (O w2914))))
private abbrev w2926 : Bits := I (O (O (I (O (I (I w2919))))))
private abbrev w2928 : Bits := I (I w2926)
private abbrev w2942 : Bits := I (I (O (O (I (I (O (O (I w2914))))))))
private abbrev w2943 : Bits := I w2942
private abbrev w2945 : Bits := I (O w2943)
private abbrev w2947 : Bits := O (O w2945)
private abbrev w2960 : Bits := I (O (O (I (O (O (I w2945))))))

private theorem d12 : B w75 w77 :=
  .b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _))))))
private theorem d34 : E w67 w97 :=
  .e1 (.b0 (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1b (.b0 (.a1b (.b0 (.a1b (.b0 (.a0 _)))))))) (.a0 _)))))) (.a1b (.b0 (.a0 _)))
private theorem d40 : C w77 w103 :=
  .c1 (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e d34)))))
private theorem d60 : A (I w94) (I (O (O (I (O (O (O (O w113)))))))) :=
  .a1g (.g1e (.e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))) (.a1b (.b0 (.a1b (.b0 (.a0 _)))))))
private theorem d91 : A (I (O (I (I (I (O (O (I w113)))))))) w152 :=
  .a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))))))))
private theorem d96 : G w102 w157 :=
  .g1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) d60)))) (.c1 (.e0 (.c1 (.e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))) d91))))
private theorem d118 : E w147 w177 :=
  .e1 (.b0 (.a0 _)) (.a1g (.g1e (.e0 (.c1 (.e1 (.b0 (.a1b (.b0 (.a1b (.b0 (.a1b (.b0 (.a0 _)))))))) (.a0 _))))))
private theorem d144 : G w176 (I (I (I (O (O (O (O w195))))))) :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))) (.a1b (.b0 (.a1b (.b0 (.a0 _)))))))
private theorem d159 : E (I (O (O (I (I w177))))) w219 :=
  .e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b1 d144) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))))))))
private theorem d164 : A w157 w226 :=
  .a1g (.g1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 d118)))))) (.c1 (.e0 (.c1 d159))))
private theorem d168 : C (I (I w103)) w230 :=
  .c1 (.e1 (.b1 d96) (.a1b (.b0 d164)))
private theorem d215 : E (I (I (I (I (O (I w25)))))) (I (O (O w267))) :=
  .e1 (.b1 (.g1e (.e1 (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))) (.a1b (.b0 (.a0 _)))))) (.a1b (.b0 (.a1b (.b0 (.a0 _)))))
private theorem d227 : G w206 w282 :=
  .g1b (.b1 (.g1e (.e0 (.c1 (.e0 (.c1 (.e0 (.c1 (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))))))))) (.c1 (.e0 (.c1 (.e1 (.b1 (.g1e d215)) (.a1b (.b0 (.a1b (.b0 (.a0 _)))))))))
private theorem d235 : G w218 w294 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g d227)))))))
private theorem d256 : A (I w282) (I (O (O (I (O (O (O (O w306)))))))) :=
  .a1g (.g1e (.e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))) (.a1b (.b0 (.a1b (.b0 (.a0 _)))))))
private theorem d273 : E w288 (I (O (O w328))) :=
  .e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) d256))) (.a1b (.b0 (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))))))
private theorem d300 : A (I w265) (O (O w353)) :=
  .a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a1b (.b0 (.a0 _)))))))))))
private theorem d312 : B w324 w368 :=
  .b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) d300))) (.a1b (.b0 (.a1b (.b0 (.a0 _))))))))
private theorem d326 : A (I w328) w384 :=
  .a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 d312 (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))))))))
private theorem d334 : E (O w294) w393 :=
  .e0 (.c1 (.e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 d273))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) d326)))))))
private theorem d365 : E w353 w418 :=
  .e1 (.b0 (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))))) (.a1b (.b0 (.a0 _)))
private theorem d375 : B w381 w431 :=
  .b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e d365)))))))))
private theorem d422 : E w415 (I (O (O (O (O w471))))) :=
  .e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a1b (.b0 (.a0 _)))))))))))) (.a1b (.b0 (.a1b (.b0 (.a0 _)))))
private theorem d438 : C (I (I (I (I (O (I w415)))))) w491 :=
  .c1 (.e1 (.b1 (.g1e (.e0 (.c1 d422)))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))))))
private theorem d443 : E w428 w499 :=
  .e1 (.b0 (.a0 _)) (.a1g (.g1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _))))) (.c1 (.e0 d438))))
private theorem d473 : G w488 w526 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))))))
private theorem d496 : E (I (O (O w526))) w550 :=
  .e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e0 (.c1 (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _))))))))))
private theorem d503 : E w498 (I (O (O w556))) :=
  .e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g d473)))) (.c1 (.e0 (.c1 d496))))))
private theorem d525 : E (I (I (I (O (O (I (I w499))))))) w582 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b1 (.g1e d503)) (.a1b (.b0 (.a1b (.b0 (.a0 _))))))))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))))
private theorem d529 : G (I (I (I (O (O (I (O (O w431)))))))) w586 :=
  .g1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e0 (.c1 d443)))))))) (.c1 (.e0 (.c1 d525)))
private theorem d533 : E w393 w592 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b d375)))))))) (.a1b (.b0 (.a1g d529)))
private theorem d542 : C (I w226) w602 :=
  .c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b1 (.g1b (.b1 d235) (.c1 d334))) (.a1b (.b0 (.a1g (.g1e d533))))))))
private theorem d543 : G w230 w604 :=
  .g1b (.b0 (.a0 _)) d542
private theorem d566 : B [] w0 :=
  .bNil
private theorem d570 : G w3 w616 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 d566 (.a1b d566)))
private theorem d583 : B w4 w629 :=
  .b1 d570
private theorem d585 : B w617 w631 :=
  .b0 (.a1b d583)
private theorem d586 : A w629 w633 :=
  .a1b d585
private theorem d595 : E w540 w644 :=
  .e1 (.b1 (.g1e (.e0 (.c1 (.e1 (.b0 (.a1g d570)) (.a1b (.b0 (.a0 _)))))))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 d583 d586))))))))
private theorem d617 : B w633 w662 :=
  .b0 (.a0 _)
private theorem d619 : B w631 w663 :=
  .b0 (.a0 _)
private theorem d628 : G w644 w675 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 d617 (.a1b d619))))))))
private theorem d639 : A w631 w685 :=
  .a0 _
private theorem d640 : E w629 w686 :=
  .e1 d585 d639
private theorem d652 : G w673 (I w698) :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e d640)))))) (.a1b (.b0 (.a0 _)))))
private theorem d658 : B w630 w633 :=
  .b0 d586
private theorem d661 : G w686 w705 :=
  .g1e (.e1 d658 (.a0 _))
private theorem d672 : E w675 w720 :=
  .e1 (.b1 d652) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g d661))))))))))
private theorem d679 : C (I (I (I (I (I (O (O w644))))))) w728 :=
  .c1 (.e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g d628)))) (.a1b (.b0 (.a1g (.g1b (.b0 (.a0 _)) (.c1 d672))))))
private theorem d684 : E w553 (I (O (O (I (O (O w730)))))) :=
  .e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e d595)))))))))) (.a1b (.b0 (.a1g (.g1b (.b0 (.a0 _)) d679))))
private theorem d707 : E w704 w751 :=
  .e1 (.b0 d639) (.a1b d658)
private theorem d717 : G w717 w763 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e d707)))))))))
private theorem d738 : E w751 w783 :=
  .e1 (.b0 (.a0 _)) (.a1b d617)
private theorem d743 : B w782 w788 :=
  .b0 (.a0 _)
private theorem d745 : G w662 w789 :=
  .g1b d619 (.c1 d640)
private theorem d749 : A (I w784) w796 :=
  .a1g (.g1e (.e1 d743 (.a1g d745)))
private theorem d757 : B w762 w805 :=
  .b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 d738))) (.a1b (.b0 d749)))))))
private theorem d766 : B w703 w810 :=
  .b1 d661
private theorem d768 : E w706 w811 :=
  .e0 (.c1 d707)
private theorem d775 : E w796 w821 :=
  .e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b d766 (.c1 d768))))))
private theorem d785 : E (I (O (O w763))) w835 :=
  .e1 (.b0 (.a0 _)) (.a1g (.g1b d757 (.c1 (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 d775)))))))))
private theorem d795 : E w730 w847 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g d717))))))))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e0 (.c1 d785)))))))))
private theorem d804 : E w573 w859 :=
  .e1 (.b1 (.g1e (.e0 (.c1 d684)))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 d795))))))))
private theorem d834 : G w780 w783 :=
  .g1e d738
private theorem d845 : E w820 w895 :=
  .e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b1 d834) (.a1b (.b0 (.a1b d743)))))))))
private theorem d846 : G w821 w895 :=
  .g1e d845
private theorem d862 : E w894 w911 :=
  .e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))))
private theorem d874 : B w910 w923 :=
  .b0 (.a0 _)
private theorem d888 : E w908 w938 :=
  .e1 (.b0 (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b1 d745) (.a1b (.b0 (.a1b d766))))))))) (.a0 _)
private theorem d904 : E w937 w954 :=
  .e1 (.b0 (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))))) (.a0 _)
private theorem d914 : E (I (O (O (I (I (I (I w911))))))) w966 :=
  .e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b1 (.g1b d874 (.c1 d888))) (.a1b (.b0 (.a1b (.b1 (.g1e d904)))))))))
private theorem d918 : G w829 (I (I w968)) :=
  .g1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b1 d846) (.c1 (.e0 (.c1 d862)))))))) (.c1 (.e0 (.c1 d914)))
private theorem d942 : E w968 w994 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _))))) (.a1b (.b0 (.a1b (.b1 (.g1e (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))))))
private theorem d966 : A (I (I (I (O (O (I (O (O w994)))))))) w1020 :=
  .a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))))))
private theorem d970 : G w837 w1023 :=
  .g1e (.e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b1 d918) (.a1b (.b0 (.a1g (.g1e d942)))))))) (.a1b (.b0 d966)))
private theorem d996 : E w953 w1046 :=
  .e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)
private theorem d1011 : E w1011 w1062 :=
  .e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e0 (.c1 (.e1 (.b0 (.a1g (.g1e (.e0 (.c1 d996))))) (.a1b (.b0 (.a0 _)))))))))
private theorem d1021 : A (I w1023) w1076 :=
  .a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e d1011)))))))))
private theorem d1031 : E w849 w1088 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g d970)))))))) (.a1b (.b0 (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) d1021)))))))))
private theorem d1056 : G (I (O (O (I (O (I (I w1088))))))) w1114 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))) (.a1b (.b0 (.a0 _)))))
private theorem d1061 : E w861 (I (O (O (O (O w1116))))) :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 d1031)))))))) (.a1b (.b0 (.a1b (.b1 d1056))))
private theorem d1075 : E (I (I (I (O (O w861))))) w1136 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 d1061))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))))
private theorem d1079 : G w584 (I w1139) :=
  .g1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 d804))))))) (.c1 (.e0 (.c1 d1075)))
private theorem d1110 : B w1072 (I w1163) :=
  .b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))))))
private theorem d1123 : G w1045 w1174 :=
  .g1e (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e d768))))))
private theorem d1135 : B w1173 w1186 :=
  .b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1g d834)) (.a1b (.b0 (.a0 _))))))
private theorem d1150 : E w1059 w1203 :=
  .e1 (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b1 d1123) (.a1b (.b0 (.a1b d1135))))))))))) (.a1b (.b0 (.a0 _)))
private theorem d1170 : G (I w1203) w1221 :=
  .g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))))))
private theorem d1179 : E w1163 w1233 :=
  .e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b1 (.g1e (.e0 (.c1 d1150)))) (.a1b (.b0 (.a1g d1170))))))))
private theorem d1190 : B w1102 w1247 :=
  .b1 (.g1e (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b d1110 (.c1 d1179))))))))))
private theorem d1202 : E w1116 w1261 :=
  .e1 (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b d1190)))))))) (.a1b (.b0 (.a0 _)))
private theorem d1247 : G w1221 w1297 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1b (.b1 (.g1e (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))))) (.a0 _)))
private theorem d1265 : B w1185 w1314 :=
  .b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) d749)))
private theorem d1267 : B w1313 w1315 :=
  .b0 (.a0 _)
private theorem d1290 : G w1297 (I (I w1336)) :=
  .g1b (.b1 (.g1e (.e1 (.b0 (.a1b (.b0 (.a1g (.g1e (.e0 (.c1 (.e1 d1265 (.a1b d1267))))))))) (.a0 _)))) (.c1 (.e0 (.c1 (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))))
private theorem d1299 : G w807 w821 :=
  .g1e d775
private theorem d1322 : G w1336 (I (I w1368)) :=
  .g1b (.b1 (.g1e (.e1 (.b0 (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 d1299))))))) (.a0 _)))) (.c1 (.e0 (.c1 (.e1 (.b0 (.a1b (.b0 (.a1b (.b0 (.a0 _)))))) (.a0 _)))))
private theorem d1340 : E w1368 w1389 :=
  .e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a1g (.g1e (.e0 (.c1 d845))))))))) (.a1b (.b0 (.a1b (.b0 (.a0 _)))))
private theorem d1351 : E (I (I (I (I (O (O w1297)))))) w1403 :=
  .e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g d1290)))) (.a1b (.b0 (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b1 d1322) (.a1b (.b0 (.a1g (.g1e d1340))))))))))
private theorem d1357 : E w1233 w1411 :=
  .e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g d1247)))))))) (.a1b (.b0 (.a1g (.g1b (.b0 (.a0 _)) (.c1 d1351)))))
private theorem d1370 : E w1247 w1426 :=
  .e1 (.b0 (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e d1357))))))))))) (.a0 _)
private theorem d1380 : G w1264 (I (I (I (O (O (I (O w1432))))))) :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 d1370)))))))))
private theorem d1402 : C w1422 (I w1457) :=
  .c1 (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _))))))))
private theorem d1429 : B w1397 w1481 :=
  .b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))))))
private theorem d1462 : E w1470 w1514 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b1 (.g1e d862)) (.a1b (.b0 (.a1b d874))))))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))))
private theorem d1481 : A (I (I w1514)) w1535 :=
  .a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e d888)))))))))
private theorem d1492 : E w1481 w1547 :=
  .e1 (.b0 (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 d1462))) (.a1b (.b0 d1481))))))) (.a1b (.b0 (.a0 _)))
private theorem d1499 : E w1405 w1556 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b d1429))))) (.a1b (.b0 (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 d1492))))))
private theorem d1515 : E w1452 (I (O (O (O (O w1568))))) :=
  .e1 (.b1 (.g1e (.e1 (.b0 (.a1g (.g1b (.b0 (.a0 _)) (.c1 d1499)))) (.a1b (.b0 (.a0 _)))))) (.a1b (.b0 (.a1b (.b0 (.a0 _)))))
private theorem d1529 : E w1457 w1588 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 d1515))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))))
private theorem d1539 : C w1432 w1599 :=
  .c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b1 (.g1e (.e0 d1402))) (.a1b (.b0 (.a1b (.b1 (.g1e d1529)))))))))
private theorem d1551 : E (I (O (O (I (I (I w1264)))))) w1615 :=
  .e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b1 d1380) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e0 d1539)))))))))))
private theorem d1555 : G w1139 w1619 :=
  .g1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e d1202))))))))) (.c1 (.e0 (.c1 d1551)))
private theorem d1565 : G w595 w1633 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b1 d1079) (.a1b (.b0 (.a1g d1555)))))))))
private theorem d1613 : E w1600 w1675 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))))))))
private theorem d1622 : A (I w1611) w1688 :=
  .a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e d1613))))))))
private theorem d1658 : A (I w1579) w1716 :=
  .a1b (.b1 (.g1e (.e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))) (.a1b (.b0 (.a1b (.b0 (.a0 _))))))))
private theorem d1670 : E w1668 w1730 :=
  .e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) d1658))))) (.a1b (.b0 (.a0 _))))))
private theorem d1679 : A (I w1679) w1743 :=
  .a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e d1670))))))))
private theorem d1715 : E w1719 w1773 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _))))) (.a1b (.b0 (.a1b (.b1 (.g1e (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))))))
private theorem d1725 : B w1735 (I (O (I (O (O w1781))))) :=
  .b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e d1715)))))))))
private theorem d1737 : C (I w1743) w1799 :=
  .c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 d1725 (.a1b (.b0 (.a1b (.b0 (.a0 _)))))))))))
private theorem d1745 : C (I (O (I w1688))) w1809 :=
  .c1 (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) d1679))) (.c1 (.e0 d1737)))))))
private theorem d1766 : G w1799 w1829 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))) (.a1b (.b0 (.a0 _)))))
private theorem d1806 : E w1535 (I (I (O (O (I (O (O w1857))))))) :=
  .e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e0 (.c1 d904)))))))))))
private theorem d1829 : E w1857 w1887 :=
  .e1 (.b0 (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b1 (.g1e d996)) (.a1b (.b0 (.a1g d1123)))))))) (.a1b (.b0 (.a0 _)))
private theorem d1839 : E w1540 w1900 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 d1806))) (.a1b (.b0 (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 d1829)))))))))
private theorem d1853 : B w1763 (O w1914) :=
  .b0 (.a1b (.b1 (.g1e (.e1 (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e d1839)))))) (.a1b (.b0 (.a0 _)))))))
private theorem d1866 : E w1778 (I (O (O (I (O (O w1924)))))) :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e0 (.c1 (.e1 d1853 (.a0 _))))))))))))
private theorem d1892 : G w1924 w1952 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1b (.b1 (.g1e (.e1 (.b0 (.a1b (.b0 (.a1b (.b0 (.a0 _)))))) (.a0 _)))))) (.a0 _)))
private theorem d1901 : E w1817 w1965 :=
  .e1 (.b1 (.g1e (.e0 (.c1 d1866)))) (.a1b (.b0 (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g d1892))))))))
private theorem d1911 : E w1801 w1978 :=
  .e1 (.b1 d1766) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 d1901)))))))))
private theorem d1925 : A (I (I w1809)) w1994 :=
  .a1g (.g1e (.e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e d1911)))))) (.a1b (.b0 (.a1b (.b0 (.a0 _)))))))
private theorem d1930 : G w1622 w1999 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b1 (.g1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) d1622))) d1745)) (.a1b (.b0 d1925))))
private theorem d1944 : E w1633 (I (O (O (O (O w2011))))) :=
  .e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g d1930)))))))) (.a1b (.b0 (.a1b (.b0 (.a0 _)))))
private theorem d1958 : E (I (I (I (O (O w1633))))) w2031 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 d1944))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))))
private theorem d1963 : A w604 w2038 :=
  .a1g (.g1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g d1565))))) (.c1 (.e0 (.c1 d1958))))
private theorem d1991 : B w1999 (I (O (I w2058))) :=
  .b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))))))
private theorem d2017 : E w2058 w2086 :=
  .e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))))))))
private theorem d2027 : E w2022 w2098 :=
  .e1 (.b1 (.g1e (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1b d1991)))))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e0 (.c1 d2017)))))))))
private theorem d2072 : G w1972 w2138 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))) (.a1b (.b0 (.a0 _)))))
private theorem d2086 : G (I (O (I w2078))) (I (I (I (O (O (I w2144)))))) :=
  .g1e (.e0 (.c1 (.e1 (.b0 (.a1g (.g1e (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1g d2072))))))) (.a1b (.b0 (.a0 _))))))
private theorem d2147 : E (I (I (I (O (O w1314))))) w2206 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 d1267 (.a1g d1299))))) (.a1b (.b0 (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g d846)))))))
private theorem d2153 : E w1884 w2214 :=
  .e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 d1135 (.a1b d1265)))))))) (.a1b (.b0 (.a1g (.g1b (.b0 (.a0 _)) (.c1 d2147)))))
private theorem d2172 : G w2214 w2232 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))))))
private theorem d2180 : A w1893 (I (O (O w2241))) :=
  .a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 d2153))) (.a1b (.b0 (.a1b (.b1 d2172)))))))
private theorem d2193 : E w1908 w2258 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 d2180) (.a1b (.b0 (.a0 _)))))))))))
private theorem d2215 : G w1952 w2280 :=
  .g1b (.b1 (.g1e (.e1 (.b0 (.a1b (.b0 (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e0 (.c1 d2193)))))))) (.a0 _)))) (.c1 (.e0 (.c1 (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))))
private theorem d2227 : G w2133 w2294 :=
  .g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g d2215)))))) (.a0 _)))))
private theorem d2241 : E w2144 w2311 :=
  .e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g d2227)))))))) (.a1b (.b0 (.a1b (.b0 (.a0 _)))))
private theorem d2253 : G w2088 w2325 :=
  .g1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _))))) (.c1 (.e0 (.c1 (.e1 (.b1 d2086) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e d2241)))))))))))
private theorem d2284 : G w2321 w2356 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))))))
private theorem d2319 : G w2248 w2382 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))) (.a1b (.b0 (.a1b (.b0 (.a0 _)))))))
private theorem d2344 : E (I (O (O (I (I (O (O w2382))))))) w2410 :=
  .e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))))))
private theorem d2350 : E w2260 (I (O (O w2414))) :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g d2319)))))))) (.a1b (.b0 (.a1b (.b1 (.g1e d2344)))))
private theorem d2370 : G w2278 (I w2435) :=
  .g1b (.b1 (.g1e (.e1 (.b0 (.a1b (.b1 (.g1e d2350)))) (.a0 _)))) (.c1 (.e0 (.c1 (.e1 (.b0 (.a1b (.b0 (.a1b (.b0 (.a0 _)))))) (.a0 _)))))
private theorem d2388 : G w2435 w2453 :=
  .g1e (.e1 (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a1b (.b0 (.a0 _)))))))) (.a1b (.b0 (.a1b (.b0 (.a0 _))))))
private theorem d2400 : E w2289 w2468 :=
  .e1 (.b0 (.a1b (.b0 (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b1 d2370) (.a1b (.b0 (.a1g d2388)))))))))) (.a0 _)
private theorem d2426 : E (I (O (O (I (I (O (O w2468))))))) w2495 :=
  .e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))))))
private theorem d2432 : E w2344 w2502 :=
  .e1 (.b1 (.g1e (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e d2400)))))))))) (.a1b (.b0 (.a1b (.b1 (.g1e d2426)))))
private theorem d2444 : B (O w2356) w2516 :=
  .b0 (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 d2432))))) (.a0 _))))))
private theorem d2454 : G (I (I (O (O (I (I (O (O w2325)))))))) w2528 :=
  .g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b1 d2284) (.a1b d2444)))))))))
private theorem d2459 : E w2100 (I (O (O (O (O w2530))))) :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g d2253)))))))) (.a1b (.b0 (.a1b (.b1 d2454))))
private theorem d2473 : E (I (I (I (O (O w2100))))) w2550 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 d2459))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))))
private theorem d2477 : G w2033 (I w2553) :=
  .g1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 d2027))))))) (.c1 (.e0 (.c1 d2473)))
private theorem d2501 : G w2530 w2574 :=
  .g1e (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _))))))))
private theorem d2540 : A w2512 (O w2612) :=
  .a1b (.b1 (.g1e (.e1 (.b0 (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))))) (.a0 _))))
private theorem d2550 : E w2568 (I (O (O (I (O (O (I w2616))))))) :=
  .e1 (.b1 (.g1e (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))) (.a1b (.b0 (.a1g (.g1e (.e0 (.c1 (.e1 (.b0 d2540) (.a0 _))))))))
private theorem d2591 : B w2461 w2658 :=
  .b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))))))
private theorem d2603 : E w2496 (I (I w2670)) :=
  .e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a1b d2591)) (.a0 _)))))))))
private theorem d2640 : G w2412 w2702 :=
  .g1e (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _))))))))
private theorem d2650 : E w2655 w2716 :=
  .e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 d2640)))))))))
private theorem d2662 : G w2670 w2729 :=
  .g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e0 (.c1 (.e0 (.c1 d2650)))))))))))
private theorem d2674 : E (I (I (I (O (I w2602))))) w2744 :=
  .e1 (.b1 (.g1e (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e d2603)))))))) (.a1b (.b0 (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1b (.b1 d2662))) (.a0 _))))))))
private theorem d2680 : E w2616 w2751 :=
  .e1 (.b1 (.g1e (.e0 (.c1 (.e0 (.c1 (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))))))) (.a1b (.b0 (.a1b (.b1 (.g1e d2674)))))
private theorem d2690 : E w2573 w2764 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 d2550))) (.a1b (.b0 (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1g (.g1e d2680)))))))))
private theorem d2702 : C (I (O (I (I w2583)))) w2777 :=
  .c1 (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e0 (.c1 d2690)))))))))))
private theorem d2703 : G w2553 w2779 :=
  .g1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 d2501))))))))) d2702
private theorem d2713 : A (I (I (I (O (O w2038))))) w2797 :=
  .a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b1 d2477) (.a1b (.b0 (.a1g d2703)))))))))
private theorem d2742 : E w2775 (I (I (O (O w2819)))) :=
  .e1 (.b0 (.a0 _)) (.a1g (.g1e (.e0 (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))))))))
private theorem d2784 : E w2756 w2862 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))) (.a1b (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _)))))))))
private theorem d2798 : E w2819 w2877 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1b (.b0 (.a0 _)))) (.a0 _))))) (.a1b (.b0 (.a1b (.b1 (.g1e (.e1 (.b0 (.a1b (.b1 (.g1e (.e0 (.c1 d2784)))))) (.a0 _)))))))
private theorem d2807 : E w2782 (I (I (O (O w2885)))) :=
  .e1 (.b0 (.a0 _)) (.a1g (.g1e (.e1 (.b1 (.g1e d2742)) (.a1b (.b0 (.a1g (.g1b (.b0 (.a0 _)) (.c1 d2798))))))))
private theorem d2828 : G w2885 w2908 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))))))
private theorem d2836 : E w2787 w2919 :=
  .e1 (.b1 (.g1b (.b0 (.a0 _)) (.c1 d2807))) (.a1b (.b0 (.a1b (.b1 (.g1e (.e1 (.b0 (.a0 _)) (.a1g d2828)))))))
private theorem d2843 : G w2800 w2928 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a0 _)) (.a1b (.b1 (.g1b (.b0 (.a0 _)) (.c1 d2836))))))
private theorem d2860 : G w2926 w2943 :=
  .g1b (.b0 (.a0 _)) (.c1 (.e1 (.b0 (.a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _))))))) (.a1b (.b0 (.a0 _)))))
private theorem d2862 : A w2928 w2947 :=
  .a1b (.b1 d2860)
private theorem d2870 : A (I (I (I (O (O w2947))))) w2960 :=
  .a1g (.g1e (.e1 (.b0 (.a0 _)) (.a1b (.b0 (.a0 _)))))

/-- Entry 43965339323187153255. -/
abbrev sample : Bits :=
  [true, true, true, false, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, true, false, true, true, false, true, false, false, true, true, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, true, false, false, false, true, true, false, false, true]

/-- 5495667415550414793 -/
private abbrev afterEntry := w230
private theorem entry : Enter sample afterEntry := ⟨_,_,d12,d40,d168⟩

/-- 7010901310687854765260551690912314997019024585 -/
private abbrev afterOne := w2800
private theorem first : Pay afterEntry afterOne := ⟨_,_,_,d543,d1963,d2713,rfl⟩

/-- 448697683884022704976675308220889352928345093705 -/
private abbrev afterTwo := (I (O (O w2960)))
private theorem second : Pay afterOne afterTwo := ⟨_,_,_,d2843,d2862,d2870,rfl⟩

theorem witness :
    DoubleLoss sample ∧ Failure (.base sample) 1 ∧
    ∀ m, ¬ Reached (.base sample) m := by
  refine ⟨⟨_,_,_,entry,first,second⟩, ?_, ?_⟩
  · exact .step (entry.row 1) (.step (.p first) (.step (.p second) (.stop _)))
  · intro m
    exact excluded_suffix (sample.drop 9) m

#print axioms witness

end Digits403.Loss.Sample
