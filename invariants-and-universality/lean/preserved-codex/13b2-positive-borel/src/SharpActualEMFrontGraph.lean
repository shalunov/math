import SharpActualEMFront
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A Y W i j n s t a b c p d v Q D E T γ σ L k : V.obj}
  {H : V.obj → Prop}


private def frontLater (V : ZFCModel.{0}) (Y W i n s : V.obj) :=
  V.Map s n W ∧ (∀ h x, V.mem h n → V.atPair s h x → V.mem x Y ∧ ¬ V.mem x i) ∧
    ∀ h l x y, V.mem h n → V.mem l n → V.mem h l → V.atPair s h x → V.atPair s l y → V.mem x y

private theorem frontLaterRead :
    frontLater V Y W i n s ↔ sharpEMFrameLater V W (fun u => V.mem u Y) i n s := by
  constructor
  · rintro ⟨sm,above,inc⟩
    exact ⟨sm,fun h hn => above _ _ hn (sm.2 h hn).2,
      fun h l hn ln hl => inc h l _ _ hn ln hl (sm.2 _ hn).2 (sm.2 _ ln).2⟩
  rintro ⟨sm,above,inc⟩
  refine ⟨sm,?_,?_⟩
  · intro h x hn hx
    rw [← map_at sm hx]
    exact above _ hn
  intro h l x y hn ln hl hx ly
  rw [← map_at sm hx,← map_at sm ly]
  exact inc _ _ hn ln hl

private def frontPair (V : ZFCModel.{0}) (o A W i n s t a b : V.obj) :=
  V.Map a o W ∧ V.Map b o W ∧
    ∀ h x y, V.mem h o → V.atPair a h x → V.atPair b h y →
      (x = y ∧ (x = A ∨ V.mem x i)) ∨ ∃ l, V.mem l n ∧ V.atPair s l x ∧ V.atPair t l y

private theorem frontPairRead (sm : V.Map s n W) (tm : V.Map t n W) :
    frontPair V V.omega A W i n s t a b ↔ sharpEMReadPair V A W i n s t a b := by
  constructor
  · rintro ⟨am,bm,pair⟩
    refine ⟨am,bm,?_⟩
    intro h hw
    rcases pair _ _ _ hw (am.2 _ hw).2 (bm.2 _ hw).2 with e|⟨l,ln,lx,ly⟩
    · exact .inl e
    · exact .inr ⟨l,ln,map_at sm lx,map_at tm ly⟩
  rintro ⟨am,bm,pair⟩
  refine ⟨am,bm,?_⟩
  intro h x y hw hx hy
  rw [← map_at am hx,← map_at bm hy]
  rcases pair h hw with e|⟨l,ln,lx,ly⟩
  · exact .inl e
  · exact .inr ⟨l,ln,lx ▸ (sm.2 _ ln).2,ly ▸ (tm.2 _ ln).2⟩

private def frontBad (V : ZFCModel.{0}) (o z A Y W T j p : V.obj) :=
  ∃ i n s t a b, V.mem i Y ∧ V.mem n o ∧ V.mem z n ∧
    frontLater V Y W i n s ∧ frontLater V Y W i n t ∧
    V.atPair s z j ∧ V.atPair t z i ∧ V.mem i j ∧
    (∀ h x, V.mem h n → h ≠ z → V.atPair s h x → V.atPair t h x) ∧
    frontPair V o A W i n s t a b ∧ ¬ (V.atPair T p a ↔ V.atPair T p b)

private theorem frontBadRead :
    frontBad V V.omega V.empty A Y W T j p ↔ sharpEMFrontBad V A Y W T j p := by
  constructor
  · rintro ⟨i,n,s,t,a,b,iy,nw,zn,gs,gt,hi,lo,ij,rest,ab,diff⟩
    have ls := frontLaterRead.mp gs
    have lt := frontLaterRead.mp gt
    exact ⟨i,n,s,t,a,b,⟨iy,nw,zn,ls,lt,map_at ls.1 hi,map_at lt.1 lo,ij,
      fun h hn ne => (map_at lt.1 (rest h _ hn ne (ls.1.2 _ hn).2)).symm⟩,
      (frontPairRead ls.1 lt.1).mp ab,diff⟩
  rintro ⟨i,n,s,t,a,b,f,pair,diff⟩
  have sm := f.upper.1
  have tm := f.lower.1
  refine ⟨i,n,s,t,a,b,f.base,f.len,f.zero,frontLaterRead.mpr f.upper,
    frontLaterRead.mpr f.lower,f.hi ▸ (sm.2 _ f.zero).2,f.lo ▸ (tm.2 _ f.zero).2,
    f.step,?_,(frontPairRead sm tm).mpr pair,diff⟩
  intro h x hn ne hx
  rw [← map_at sm hx,f.rest h hn ne]
  exact (tm.2 _ hn).2

private theorem frontBadDef (V : ZFCModel.{0}) (o z A Y W T j p : Nat) :
    V.D (fun s => frontBad V (s o) (s z) (s A) (s Y) (s W) (s T) (s j) (s p)) := by
  unfold frontBad frontLater frontPair
  repeat first | apply D.graph | apply D.atom | apply D.atPair | apply D.equal
               | apply D.both | apply D.either | apply D.iff | apply D.neg
               | apply D.imp | apply D.some | apply D.every

theorem sharp_actual_em_front_graph (V : ZFCModel.{0}) (A Y W T D : V.obj) :
    ∃ R, V.Rel Y D R (sharpEMFrontBad V A Y W T) := by
  obtain ⟨R,r⟩ := V.relate Y D
    (push V.omega (push V.empty (push A (push Y (push W (V.env T))))))
    (fun z => frontBad V (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 0) (z 1))
    (frontBadDef V 5 6 7 8 9 10 0 1)
  exact ⟨R,r.1,fun j p jy pd => (r.2 _ _ jy pd).trans frontBadRead⟩

end IU13B2.Dyadic.InternalTree.Loom
