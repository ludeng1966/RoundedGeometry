import RN32Proof.BoxEdge

open Lean.Grind Std
namespace RN.Mixed
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192

private theorem convert (F : Format) (i : Int) (x y : Rat)
    (hl : -F.last < i) (hu : i < F.last) (l : F.first x (i-1) = false)
    (u : F.first x i = true) (v : F.value i = y) :
    F.rn x = y := by rw [Format.rn,F.index_of_walls hl hu l u,v]

/-- Each conversion is checked against its two neighbors. Rank literals are
only hints. The result is independent of the host floating point unit. -/
theorem decimal512 :
    let y := double.rn (51190004/100000)
    0 ≤ y ∧ y < 512 ∧ edge y = 8388609/16384 ∧ probe y tau = 8388609/16384 := by
  have a := convert double 0x407ffe669057d178 (51190004/100000) (1125680092477999/2199023255552)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b := convert single 0x43fff335 (1125680092477999/2199023255552) (16773941/32768)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c := convert single 0x44000001 (16773941/32768+13421773/134217728) (8388609/16384)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d := convert double 0x4080000014f8e8bc
    (1125680092477999/2199023255552+13421773/134217728) (1125899994806831/2199023255552)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e := convert double 0x408000002f2fcba7
    (1125899994806831/2199023255552+7378697629483821/147573952589676412928)
    (4503600419031975/8796093022208)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have f := convert single 0x44000001 (4503600419031975/8796093022208) (8388609/16384)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  dsimp only
  unfold edge probe base
  rw [a,extension_exact,tau_exact,b,c,d,e,f]
  decide +kernel

theorem dyadic512 :
    let y : Rat := 536870737/2^20
    double.rn y = y ∧ 0 ≤ y ∧ y < 512 ∧ edge y = 2097561/4096 ∧ probe y tau = 2097561/4096 := by
  have a := convert double 0x407fffff51000000 (536870737/2^20) (536870737/2^20)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b := convert single 0x43fffffb (536870737/2^20) (16777211/32768)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c := convert single 0x44000664 (16777211/32768+13421773/134217728) (2097561/4096)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d := convert double 0x408000cc754d0000
    (536870737/2^20+13421773/134217728) (68732876109/134217728)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e := convert double 0x408000cc8f83e2eb
    (68732876109/134217728+7378697629483821/147573952589676412928)
    (4504478208484075/8796093022208)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have f := convert single 0x44000664 (4504478208484075/8796093022208) (2097561/4096)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  dsimp only
  unfold edge probe base
  rw [a,extension_exact,tau_exact,b,c,d,e,f]
  decide +kernel

end RN.Mixed
