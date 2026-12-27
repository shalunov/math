import StrictLimits1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}} {α : Type (u+2)} [NormedAddCommGroup α]
open Filter Topology

variable (p : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))
variable {C₀ : S.{u}} (q : Seqs p C₀)
variable (L : Classes p q X)

theorem classDistance (c : Frame V m) (hq : OrderCode V N Q)
    (hp : P₀ ∈ V) (sq : squareSet X P₀) :
    ∃ Y ∈ V, ∃ D₀ ∈ V, SetFunction P₀ Y D₀ ∧ ∀ a b d, pairSet (pairSet a b) d ∈ D₀ →
      Strict N d (dist (L.val a) (L.val b)) := by
  obtain ⟨w,hw,sw⟩ := c.prod p.omega p.omega
  obtain ⟨Y,hY,all⟩ := c.power hw
  let test := Within (X := X) (V := V) O U δ Z Q
  let r := fun (t d : S.{u}) => ∀ i ∈ w, i ∈ d ↔ test t i
  have rel : Relation c r := fun x y =>
    (con c hw).all (((var c).mem y.wk).bi (withinD p q L c hq x.wk (var c)))
  have sub (d) (h : d ∈ Y) : Normalize.sub d w :=
    fun _ e => PSet.subset_iff.mp ((all _ (c.down hY h)).mp h) e
  have maps : MapsTo P₀ Y r := by
    intro t ht
    obtain ⟨d,hd,u⟩ := separate c hw (test t) (withinD p q L c hq (con c (c.down hp ht)) (var c))
    refine ⟨⟨_,(all _ hd).mpr (PSet.subset_iff.mpr fun _ h => ((u _).mp h).1),
      fun i hi => (u i).trans (and_iff_right hi)⟩,?_⟩
    intro a ha b hb x y
    apply PSet.Mem.ext
    exact fun i => ⟨fun h => (y _ (sub _ ha _ h)).mpr ((x _ (sub _ ha _ h)).mp h),
      fun h => (x _ (sub _ hb _ h)).mpr ((y _ (sub _ hb _ h)).mp h)⟩
  obtain ⟨D₀,hD,fn,h⟩ := rel.graph hp hY maps
  refine ⟨_,hY,_,hD,fn,fun a b d u => ?_⟩
  obtain ⟨ht,hd⟩ := typed fn u
  obtain ⟨ha,hb⟩ := (prodPair sq).mp ht
  have v := (h _ ht _ hd).mp u
  have read (i j : ℕ) := (v _ ((prodPair sw).mpr ⟨N.mem i,N.mem j⟩)).trans
    (withinIff p q L c hq ha hb (.refl _) i j)
  refine ⟨?_,read⟩
  intro x hx
  obtain ⟨i,hi,j,hj,z⟩ := (sw _).mp (sub d hd _ hx)
  obtain ⟨l,el⟩ := N.enum i hi
  obtain ⟨k,ek⟩ := N.enum j hj
  have e := z.trans (pairSet_congr el ek)
  have pos := (dist_nonneg.trans_lt ((read l k).mp ((PSet.Mem.congr_left e).mp hx)))
  exact ⟨l,k,Nat.pos_of_ne_zero (fun eq => by simp [dyad,eq] at pos),e⟩

end IU1795.Ordinary.Cauchy
end
