import IU4103TargetCodes
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

/-- An upper ordinal containing any two given ordinals. -/
theorem commonOrd (H : ZF V) {x y : V} (hx : ord x) (hy : ord y) :
    ∃ t : V, ord t ∧ x ∈ t ∧ y ∈ t := by
  obtain ⟨a,ha⟩ := adjunction H x x
  obtain ⟨b,hb⟩ := adjunction H y y
  obtain ⟨p,hp⟩ := H.2.2.2.1 a b
  obtain ⟨t,ht⟩ := H.2.2.2.2.1 p
  have spec (i : V) : i ∈ t ↔ le i x ∨ le i y := by
    refine (ht i).trans ⟨?_,?_⟩
    · rintro ⟨j,hj,k⟩
      rcases (hp j).mp hj with h|h
      · exact .inl ((ha i).mp (h ▸ k))
      · exact .inr ((hb i).mp (h ▸ k))
    · rintro (h|h)
      · exact ⟨a,(hp a).mpr (.inl rfl),(ha i).mpr h⟩
      · exact ⟨b,(hp b).mpr (.inr rfl),(hb i).mpr h⟩
  refine ⟨t,⟨?_,?_⟩,(spec x).mpr (.inl (.inr rfl)),(spec y).mpr (.inr (.inr rfl))⟩
  · intro i hi j hj
    rcases (spec i).mp hi with l|l
    · exact (spec j).mpr (.inl (.inl (subOfLe hx l _ hj)))
    · exact (spec j).mpr (.inr (.inl (subOfLe hy l _ hj)))
  · intro i hi
    rcases (spec i).mp hi with (l|l)|(l|l)
    · exact hx.2 _ l
    · exact l.symm ▸ hx.1
    · exact hy.2 _ l
    · exact l.symm ▸ hy.1

theorem compareOrd (H : ZF V) {x y : V} (hx : ord x) (hy : ord y) :
    le x y ∨ y ∈ x := by
  obtain ⟨_,h,k,l⟩ := commonOrd H hx hy
  exact comparable H h k l

/-- A violation of order-type monotonicity would have a first violated index.
The set of violated indices is formed internally. -/
theorem tailAntitone (H : ZF V) {u v a d e : V} (hu : sub u v)
    (td : tail v a d) (te : tail u a e) : le d e := by
  rcases compareOrd H td.1 te.1 with b|b
  · exact b
  obtain ⟨od,f,hf,_,ff⟩ := td
  obtain ⟨_,g,hg,onto,gg⟩ := te
  have matchAt (i : V) (hi : i ∈ d) : ∃ x j, val f i x ∧ val g j x := by
    obtain ⟨x,k⟩ := total hf hi
    have h := (typed hf k).2
    obtain ⟨j,l⟩ := onto x h.1 (fun z => h.2 (hu _ z))
    exact ⟨x,j,k,l⟩
  obtain ⟨D,p⟩ := sep H d (fun i => ∃ x j, val f i x ∧ val g j x ∧ j ∈ i)
    (ex (ex (both (valF 3 2 1) (both (valF 4 0 1) (.mem 0 2)))))
    (push f (fun _ => g)) (by intro; simp only [exS,andS,valS,sat,push])
  obtain ⟨y,k,ey,ky⟩ := matchAt e b
  obtain ⟨i,di,m⟩ := H.2.1 D (fun z => z e ((p e).mpr ⟨b,y,k,ey,ky,(typed hg ky).1⟩))
  obtain ⟨id',x,j,ix,jx,ji⟩ := (p i).mp di
  have jd := od.1 _ id' _ ji
  obtain ⟨r,l,jr,lr⟩ := matchAt j jd
  have rx := (ff _ _ _ _ jr ix).mp ji
  exact (m j ji ((p j).mpr ⟨jd,r,l,jr,lr,(gg _ _ _ _ lr jx).mpr rx⟩)).elim

def endpoint (a q : V) := ∃ d, tail q a d ∧ ∀ r, r ∈ q → ¬ tail r a d

/-- The preceding endpoint need not be selected simultaneously over cuts.
Find it as the first cut yielding exactly the specified residual. -/
theorem preceding (H : ZF V) {a u d : V} (ou : ord u) (h : tail u a d) :
    ∃ q, endpoint a q ∧ sub q u ∧ tail q a d := by
  obtain ⟨S,s⟩ := adjunction H u u
  obtain ⟨D,k⟩ := sep H S (fun r => tail r a d)
    (tailF 0 1 2) (push a (fun _ => d)) (by intro; simp only [tailS,push])
  obtain ⟨q,hq,m⟩ := H.2.1 D (fun z => z u ((k u).mpr ⟨(s u).mpr (.inr rfl),h⟩))
  obtain ⟨b,t⟩ := (k q).mp hq
  have subq := subOfLe ou ((s q).mp b)
  exact ⟨q,⟨d,t,fun r hr tr' => m r hr ((k r).mpr ⟨(s r).mpr (.inl (subq _ hr)),tr'⟩)⟩,
    subq,t⟩

def covers (Q a θ R j : V) := ∀ q U, endpoint a q → sub U θ →
  (∃ k v, adm Q a θ R k ∧ sup k U v ∧ sub q v) →
  ∀ u, sup j U u → sub q u

/-- Endpoint coverage controls all admissible costs, including at U empty. -/
theorem leastCost (H : ZF V) {a Q θ R U j u d : V} (ha : ord a)
    (hj : adm Q a θ R j) (h : covers Q a θ R j) (hU : sub U θ)
    (s : sup j U u) (l : tail u a d) :
    cost Q a θ R U d ∧ ∀ e, cost Q a θ R U e → le d e := by
  refine ⟨⟨j,u,hj,s,l⟩,?_⟩
  rintro e ⟨k,v,hk,t,p⟩
  obtain ⟨q,eq,b,r⟩ := preceding H (ordSup ha hk.1 t) p
  exact tailAntitone H (h q U eq hU ⟨k,v,hk,t,b⟩ u s) l r
end IU4103
