import IU885Pullback
/-! Twice coin mass on every finite family of words at one level. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open IU822Internal.Fair (Q)
variable {Q' p W ρ F R g C A x y B i m r G D X Y U S E : M}

theorem back_union {Z : M} (v : MapOn G (power ωₘ) (power ωₘ))
    (u : IU845.Union A B U) (l : IU845.Disjoint A B)
    (a : Back G A X) (b : Back G B Y) (c : Back G U Z) :
    IU845.Union X Y Z ∧ IU845.Disjoint X Y := by
  constructor
  · intro x
    constructor
    · intro j
      obtain ⟨_,_,e,y⟩ := (c _).mp j
      exact ((u _).mp y).imp (back_read v a e).mpr (back_read v b e).mpr
    · rintro (w|w)
      · exact back_sub v a c (fun _ t => (u _).mpr (.inl t)) _ w
      · exact back_sub v b c (fun _ t => (u _).mpr (.inr t)) _ w
  intro x h j
  obtain ⟨_,_,e,t⟩ := (a _).mp h
  exact l _ t ((back_read v b e).mp j)

def BandLimit (G ρ i d D : M) := ∀ B X x, Band i D B → Back G B X → edge ρ X x →
  ∃ a b, SizeAt D a ∧ IU845.Add ωₘ a a b ∧ ¬edge x b d

theorem band_factor (h : RepresentativeLaw Q' p W ρ) (d : Ledger ρ C)
    (v : JointSeries C g F R) (j : MapOn G (power ωₘ) (power ωₘ))
    (t : ∀ x y, edge G x y → ReadBlocks R x y) (k : i ∈ₘ ωₘ)
    (u : Sub D (power i)) (a : Band i D B) (b : Back G B X) (e : edge ρ X x) :
    ¬code (⟨card D+card D,card (power i),count_power_pos k⟩ : Price M) ∈ₘ x := by
  let c := card (power i)
  have pc : 0 < c := count_power_pos k
  have kd := Column.k_subset (k_nat i k).power u
  have main : BandLimit G ρ i c.val D := by
    refine kfin_ind kd (BandLimit G ρ i c.val) (by iu884_formula) ?_ ?_
    · intro A Y z w f y
      have m : IU845.EmptySet Y := by
        intro r r'
        obtain ⟨_,q,_,z'⟩ := (f r).mp r'
        obtain ⟨_,r'',x',_⟩ := (w q).mp z'
        exact zero _ x'
      exact ⟨_,_,(sizeAt k_empty).mpr rfl,add_at.mpr rfl,
        fun r => h.law.2.1 _ _ m y _ (edge_iff.mp r)⟩
    intro E r S s hr add ih
    by_cases inE : r ∈ₘ E
    · have eq : S = E := ZF.ext fun y => (add y).trans (or_iff_left_of_imp (fun m => m.symm ▸ inE))
      exact eq.symm ▸ ih
    intro T Z z w f y
    have ke := Column.k_subset kd s
    obtain ⟨A,pA⟩ := make_band i E
    obtain ⟨B,pB⟩ := (IU851.Join.host (model M)).cylinder (power ωₘ) i r
    obtain ⟨T',pT⟩ := back G A
    obtain ⟨Y,y',pY,gY,cy⟩ := pushed_cylinder_bound h d v j t k pB
    obtain ⟨x',gx⟩ := h.law.1.get (pull_borel v j t (pA.borel k) pT)
    obtain ⟨l,n⟩ := w.partition pA pB (u _ hr) inE add
    obtain ⟨q,o⟩ := back_union j l n pT pY f
    have sum := h.law.2.2.1 _ _ _ _ _ _ o q gx gY y
    obtain ⟨α,β,ma,mb,bnd⟩ := ih _ _ _ pA pT gx
    obtain rfl := (sizeAt ke).mp ma
    obtain rfl := add_at.mp mb
    have bnd' : ¬code (⟨card E + card E,c,pc⟩ : Price M) ∈ₘ x' :=
      fun m => bnd (edge_iff.mpr m)
    refine ⟨_,_,(sizeAt (ke.add add)).mpr rfl,add_at.mpr rfl,fun m => ?_⟩
    have y'' := edge_iff.mp m
    refine price_sum_bound (t:=⟨card S+card S,c,pc⟩) sum (h.law.1.pair gx).2
      (h.law.1.pair gY).2 bnd' cy ?_ y''
    apply le_trans (Q.add_same (card E + card E) 2 pc).1
    apply Q.le_same.mpr
    rw [card_add ke add inE]
    exact le_of_eq (by ring)
  obtain ⟨m,n,g',l,p'⟩ := main _ _ _ a b e
  obtain rfl := (sizeAt kd).mp g'
  obtain rfl := add_at.mp l
  exact fun w => p' (edge_iff.mpr w)

