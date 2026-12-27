import IntegralDecoder1636

/-! Extend the generator identity to all input words and then to
all pairs of sections in the two independently exhausted groups. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1632 IU1645 Sec
open scoped Classical
variable {A M N M' N' R : Type} [CompleteBooleanAlgebra A] [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup R] {p : A}
    {S : Space A M} {T : Space A N} {S' : Space A M'} {T' : Space A N'} {U : Space A R}

theorem pair_words {b : M → N → R} {b' : M' → N' → R}
    (h : Bi S T U b) (h' : Bi S' T' U b')
    {x : Key → M} {y : Key → N} {x' : Key → M'} {y' : Key → N'}
    {u v : Word Key}
    (e : ∀ i ∈ u.support, ∀ j ∈ v.support, p ≤ U.eq (b (x i) (y j)) (b' (x' i) (y' j))) :
    p ≤ U.eq (b (eval x u) (eval y v)) (b' (eval x' u) (eval y' v)) := by
  refine U.trans ((h.left _).word x u) (U.trans (U.word ?_) (U.symm ((h'.left _).word x' u)))
  intro i hi
  exact U.trans ((h.right (x i)).word y v)
    (U.trans (U.word (e i hi)) (U.symm ((h'.right (x' i)).word y' v)))

variable {G K : GroupName A lam} {h : G.abelian ⊤} {k : K.abelian ⊤}
    {b : Sec h → Sec k → Row A} (C : Code (inner A)) (H : SquareHost A)

theorem Stage.annihilate (D : Stage h) {u : Word Key} (hu : active D.dom p u)
    {i : Key} (hi : i ∈ u.support) :
    p ≤ (secSpace h).eq ((ord i : ℤ) • D.basis i) 0 := by
  obtain ⟨r,hr,hpr⟩ := hu i hi
  apply hpr.trans
  apply restrict_iff.mp
  rw [map_zsmul,D.kill i r hr,map_zero]

theorem fit_stage (hb : Bi (secSpace h) (secSpace k) (inner A) b)
    (D : Stage h) (E : Stage k) {f g : Key → Pt A}
    (ht : ∀ i j, H.run (pair (f i) (g j)) = C.enc (b (D.basis i) (E.basis j)))
    {x : Sec h} {y : Sec k} (hx : p ≤ D.contains x) (hy : p ≤ E.contains y) :
    p ≤ (inner A).eq ((matrix C H).op (D.entry f x) (E.entry g y)) (b x y) := by
  refine local_order fun q hq hqp => ?_
  obtain ⟨r,hr,hrq,u,hu,he⟩ := D.access hq (hqp.trans hx)
  obtain ⟨s,hs,hsr,v,hv,hf⟩ := E.access hr (hrq.trans (hqp.trans hy))
  have he' : restrict s x = restrict s (eval D.basis u) := (action h).eq_down hsr he
  have e : s ≤ (inner A).eq (b x y) (b (eval D.basis u) (eval E.basis v)) :=
    hb.congr (restrict_iff.mp he') (restrict_iff.mp hf)
  refine ⟨s,hs,hsr.trans hrq,(inner A).trans ((matrix C H).bilinear.congr
    (D.entry_at f hs (hu.down hsr) he') (E.entry_at g hs hv hf))
    ((inner A).trans (pair_words (matrix C H).bilinear hb ?_) ((inner A).symm e))⟩
  intro i hi j hj
  exact decode_at C H (ht i j)
    ((hb.left _).kill (D.annihilate (hu.down hsr) hi))
    ((hb.right _).kill (E.annihilate hv hj))

theorem fit (ht : decodes H) (hb : Bi (secSpace h) (secSpace k) (inner A) b) :
    ∃ (f : Map (secSpace h) (inner A)) (g : Map (secSpace k) (inner A)),
      ∀ (p : A) x y, p ≤ (outer A).eq ((matrix C H).product (f.run x) (g.run y))
        (fun _ => b x y) := by
  obtain ⟨D⟩ := exhaust h
  obtain ⟨E⟩ := exhaust k
  obtain ⟨f,g,he⟩ := assign ht (fun n i j => C.enc (b ((D.step n).basis i) ((E.step n).basis j)))
  exact ⟨D.embedding f,E.embedding g,fun _ x y =>
    both (le_top.trans (D.total x).ge) (le_top.trans (E.total y).ge)
      (fun n => fit_stage C H hb (D.step n) (E.step n) (he n)
        (inf_le_left.trans inf_le_right) inf_le_right)⟩
end IU.Model1636.Integral
