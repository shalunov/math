import SquareOrder1794

/-! The first unranked pair bounds the whole matched part within the
square of a successor segment. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {L m : Obj.{u}}

theorem earliest (ord : OrdinalDomain K) (s : Cartesian K K S) (f : Obj.{u} → Prop)
    (ne : ∃ p ∈ S, f p) : ∃ p ∈ S, f p ∧ ∀ q ∈ S, Earlier K q p → ¬f q := by
  obtain ⟨p₀,hp₀,f₀⟩ := ne
  obtain ⟨u,v,w,t₀⟩ := s.labels ord hp₀
  let A (a : Obj.{u}) := ∃ p ∈ S, f p ∧ ∃ x y, Label K p a x y
  obtain ⟨m,⟨p₁,hp₁,f₁,x₁,y₁,t₁⟩,hm⟩ :=
    PSet.mem_wf.has_min {m | A m} ⟨u,p₀,hp₀,f₀,v,w,t₀⟩
  let B (x : Obj.{u}) := ∃ p ∈ S, f p ∧ ∃ n y, Label K p n x y ∧ n.Equiv m
  obtain ⟨x,⟨p₂,hp₂,f₂,n₂,y₂,t₂,en₂⟩,hx⟩ :=
    PSet.mem_wf.has_min {x | B x} ⟨x₁,p₁,hp₁,f₁,_,y₁,t₁,.refl _⟩
  let D (y : Obj.{u}) := ∃ p ∈ S, f p ∧ ∃ n z, Label K p n z y ∧ n.Equiv m ∧ z.Equiv x
  obtain ⟨_,⟨p,hp,fp,_,_,t,en,ez⟩,hy⟩ :=
    PSet.mem_wf.has_min {y | D y} ⟨y₂,p₂,hp₂,f₂,_,_,t₂,en₂,.refl _⟩
  refine ⟨_,hp,fp,?_⟩
  intro q hq he fq
  obtain ⟨a,b,c,r⟩ := s.labels ord hq
  rcases (earlier_iff r t).mp he with e|⟨e,h|⟨h,h'⟩⟩
  · exact hm a ⟨q,hq,fq,b,c,r⟩ ((PSet.Mem.congr_right en).mp e)
  · exact hx b ⟨q,hq,fq,a,c,r,e.trans en⟩ ((PSet.Mem.congr_right ez).mp h)
  · exact hy c ⟨q,hq,fq,a,b,r,e.trans en,h.trans ez⟩ h'

set_option maxHeartbeats 1800000 in
theorem Ground.grid_order (d : Ground V) (hk : K ∈ V) (hs : S ∈ V) (ord : OrdinalDomain K)
    (s : Cartesian K K S) :
    ∃ L ∈ V, Arrangement S L ∧ ∀ p ∈ S, ∀ q ∈ S, Before L p q ↔ Earlier K p q := by
  have fm : Binary V (Earlier K) := by unfold Binary Earlier Peak Weak; ground_formula
  have ex : Compatible (Earlier K) := by
    rintro p q a b ep eq ⟨_,hm,_,hx,_,hy,_,hn,_,hz,_,hw,e,h,t,u⟩
    exact ⟨_,hm,_,hx,_,hy,_,hn,_,hz,_,hw,ep.symm.trans e,h,eq.symm.trans t,u⟩
  obtain ⟨L,hl,_,r⟩ := d.relation hs hs _ fm ex
  refine ⟨_,hl,⟨?_,?_⟩,r⟩
  · intro p hp q hq
    unfold Before
    rw [r _ hp _ hq,r _ hq _ hp]
    exact earlier_linear ord s hp hq
  · intro f h
    obtain ⟨_,hp,t,u⟩ := earliest ord s f h
    exact ⟨_,hp,t,fun _ hq e => u _ hq ((r _ hq _ hp).mp e)⟩

theorem Weak.trans (ord : OrdinalDomain K) (hm : m ∈ K) (h : Weak x y) (t : Weak y m) :
    Weak x m := by
  rcases t with t|t
  · rcases h with h|h
    · exact .inl ((ord.element hm).trans t h)
    exact .inl ((PSet.Mem.congr_left h).mpr t)
  exact h.move (.refl _) t

def SegmentsSmall (V K : Obj.{u}) :=
  ∀ m ∈ K, ∃ Z ∈ V, (∀ x ∈ K, ∀ y ∈ K, Weak x m → Weak y m → pairSet x y ∈ Z) ∧
    ∃ j ∈ K, SetAtMost V Z j

theorem Ground.grid_compare (d : Ground V) (hk : K ∈ V) (ord : OrdinalDomain K)
    (seg : SegmentsSmall V K) : Squared V K ∨ ¬ SetInitial V K := by
  obtain ⟨S,hs,cart⟩ := d.product hk hk
  obtain ⟨L,hl,l,r⟩ := d.grid_order hk hs ord cart
  obtain ⟨_,_,pool⟩ := d.rank_pool hs hk
  obtain ⟨F,t⟩ := pool.maximal d hk hs (PSet.subset_iff.mpr fun _ h => h) hl
  by_cases all : ∀ x ∈ S, ∃ i ∈ K, pairSet x i ∈ F
  · left
    refine ⟨_,hs,cart,d.map_bound hk hs (fun i x => pairSet x i ∈ F) ?_ ?_ ?_ all⟩
    · have hf := t.inside
      unfold Binary; ground_formula
    · exact fun _ _ _ _ ei ex => (PSet.Mem.congr_left (pairSet_congr ex ei)).mp
    · exact fun _ hi _ hx _ hy => t.matching.inverse l ord hi hx hy
  right
  intro init
  obtain ⟨p,u⟩ := not_forall.mp all
  obtain ⟨hp,miss⟩ := Classical.not_imp.mp u
  obtain ⟨m,_,_,pm⟩ := Cartesian.labels cart ord hp
  obtain ⟨Z,hz,v,j,hj,le⟩ := seg _ pm.1
  apply init j hj
  apply d.compose hk hz (d.trans hk hj) _ le
  let b (z i : Obj.{u}) := z ∈ S ∧ pairSet z i ∈ F
  apply d.map_bound hz hk b
  · have hf := t.inside
    unfold Binary b; ground_formula
  · exact fun _ _ _ _ ez ei h => ⟨(PSet.Mem.congr_left ez).mp h.1,
      (PSet.Mem.congr_left (pairSet_congr ez ei)).mp h.2⟩
  · exact fun _ _ _ hi _ hj u w => t.matching.single l ord _ u.1 _ hi _ hj u.2 w.2
  intro i hi
  obtain ⟨x,hx,e'⟩ := (t.compare l ord).resolve_left all _ hi
  have xp : Before L x p := by
    rcases l.linear _ hx _ hp with e|e|e
    · exact e
    · exact (miss ⟨_,hi,(PSet.Mem.congr_left (pairSet_congr e (.refl _))).mp e'⟩).elim
    obtain ⟨_,ji,h⟩ := (t.matching _ hx _ hi e').1 _ hp e
    exact (miss ⟨_,ord.trans hi ji,h⟩).elim
  obtain ⟨n,a,b',xn⟩ := Cartesian.labels cart ord hx
  have nm : Weak n m := ((earlier_iff xn pm).mp ((r _ hx _ hp).mp xp)).imp_right And.left
  have wa := xn.2.2.2.2.bounds
  exact ⟨x,(PSet.Mem.congr_left xn.2.2.2.1).mpr (v _ xn.2.1 _ xn.2.2.1
    (Weak.trans ord pm.1 wa.1 nm) (Weak.trans ord pm.1 wa.2 nm)),hx,e'⟩

end IU1794.Extension.Internal.Ordinary.Total
end
