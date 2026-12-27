import IU846Tail

/-! Internal induction, including at nonstandard lengths, proves that
replacing a finite prefix preserves the value of the quotient map. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal IU822Internal.DiagProb
namespace IU846.Laws
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K x y r t i j k n : M}

def sameTail (d : Data M) (n x y : M) :=
  ∀ i, d.N i → ¬ E i n → ∀ b, ap x i b ↔ ap y i b

theorem finiteChange (h : d.Inputs K) (nn : d.N n) (xc : E x d.C) (yc : E y d.C)
    (st : sameTail d n x y) : turingLe x y := by
  have : Nonempty M := ⟨d.z⟩
  let P (n : M) := ∀ x y, E x d.C → E y d.C → sameTail d n x y → turingLe x y
  have all : ∀ i, d.N i → P i := by
    apply (zf842 h.zf).induct P (by lfm)
    · intro a b ac bc ab
      have ba := (binary822 h _).mpr ac
      have bb := (binary822 h _).mpr bc
      have e : a = b := by
        apply SplitProof.binary_ext (zf822 h.zf) ba bb
        intro i ni v
        simp only [app822]
        exact ab _ ((nat822 h.zf _).mp ni) (fun e => (h.zf.empty _).mp e) v
      exact e ▸ turingLe.refl ba
    intro k l nk kl ih a b ac bc ab
    obtain ⟨u,tu,ua⟩ := cutHead h ac
    obtain ⟨v,tv,vb⟩ := cutHead h bc
    refine (restoreHead h ac tu).trans ((ih _ _ tu.1 tv.1 ?_).trans vb)
    intro i ni outside r
    obtain ⟨j,nj,ij⟩ := (zf842 h.zf).next ni
    have out : ¬ E j l := by
      intro jl
      have e := (ij i).mpr (.inr rfl)
      rcases (kl _).mp jl with jk|eq
      · exact outside ((zf842 h.zf).transNat nk _ jk _ e)
      exact outside (eq ▸ e)
    exact (tu.2 _ _ ni ij r).trans ((ab j nj out r).trans (tv.2 _ _ ni ij r).symm)
  exact all _ nn _ _ xc yc st

theorem sameDegree (h : d.Inputs K) (q : DegreeMap d) (nn : d.N n)
    (xr : ap d.q x r) (yt : ap d.q y t) (st : sameTail d n x y) : r = t := by
  have xc := (apTyped h.quotientMap.1 xr).1
  have yc := (apTyped h.quotientMap.1 yt).1
  exact (degreeOf.eq_iff (zf822 h.zf) (q _ _ xr) (q _ _ yt)).mpr
    ⟨finiteChange h nn xc yc st,finiteChange h nn yc xc (fun _ ni e b => (st _ ni e b).symm)⟩

def patch (d : Data M) (r n x y : M) :=
  E y d.C ∧ agrees y r n ∧ sameTail d n y x

theorem patchExists (h : d.Inputs K) (rc : E r d.C) (nn : d.N n) (xc : E x d.C) :
    ∃ y, patch d r n x y := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨y,yc,e⟩ := Dense.bitTape h
    (fun i => (E i n ∧ ap r i d.o) ∨ (¬ E i n ∧ ap x i d.o)) (by fm)
  refine ⟨y,yc,?_,?_⟩
  · unfold DiagProb.agrees
    simp only [memDef,app822]
    intro i inn
    have ni := natSub h.zf nn _ inn
    apply sameBit h yc rc ni
    simpa only [inn,true_and,not_true_eq_false,false_and,or_false] using e i ni
  intro i ni ne
  apply sameBit h yc xc ni
  simpa only [ne,false_and,not_false_eq_true,true_and,false_or] using e i ni

theorem patchAgree (h : d.Inputs K) {x' y' : M} (nk : d.N k) (p : patch d r n x y)
    (p' : patch d r n x' y') (a : agrees x x' k) : agrees y y' k := by
  unfold DiagProb.agrees at a ⊢
  simp only [memDef,app822] at a ⊢
  intro i ik b
  by_cases inn : E i n
  · exact (app822 _ _ _).symm.trans ((p.2.1 i ((memDef _ _).mpr inn) b).trans
      ((p'.2.1 i ((memDef _ _).mpr inn) b).symm.trans (app822 _ _ _)))
  have ni := natSub h.zf nk _ ik
  exact (p.2.2 i ni inn b).trans ((a _ ik _).trans (p'.2.2 i ni inn b).symm)

end IU846.Laws
