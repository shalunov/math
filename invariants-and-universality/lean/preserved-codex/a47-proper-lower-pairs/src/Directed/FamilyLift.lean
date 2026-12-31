import Directed.FamilyFilter
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Labels
open RR.Internal.Consumer
variable {I K D₀ : M.obj} {v : Γ → M.obj}

theorem coded_relation (ad : AD M) {L : Real M → Real M → Prop} (d : BiRegion M L)
    (t : AE (fun x => ∃ y, L x y)) :
    ∃ (g : Real M → Real M) (C : Real M), Field (fun x => (g x).v) ∧
      (∀ x, Reads C x (g x)) ∧ AE (fun x => L x (g x)) := by
  let P := fun z => ∃ x y : Real M,
    z = M.ordered x.v y.v ∧ ((∃ u, L x u) → L x y)
  have a : D (base M) P := by
    apply D.exR
    apply D.exR
    let x := (RV.view (V.last (base M))).up
    let y := RV.view (V.last (base M).up)
    apply D.and ((V.root M).up.up.eq (x.v.ord y.v))
    apply D.imp _ (d x y)
    apply D.exR
    exact d x.up (RV.view (V.last _))
  obtain ⟨R,e⟩ := sep (M.power (M.power (M.power M.omega))) a
  have b (z) : M.mem z R ↔ P z := by
    rw [e]
    refine ⟨And.right,fun p => ⟨?_,p⟩⟩
    obtain ⟨x,y,rfl,_⟩ := p
    exact pair_bound ((M.power_spec _ _).mpr x.sub) ((M.power_spec _ _).mpr y.sub)
  have ty : Typed M R := by
    intro z l
    obtain ⟨x,y,rfl,_⟩ := (b z).mp l
    exact ⟨_,_,rfl⟩
  have toR : Total M R := by
    intro x
    by_cases h : ∃ u, L x u
    · exact ⟨h.choose,(b _).mpr ⟨_,_,rfl,fun _ => h.choose_spec⟩⟩
    exact ⟨x,(b _).mpr ⟨_,_,rfl,fun v => (h v).elim⟩⟩
  obtain ⟨G,C,E,w,s,v⟩ := printed_local_selection_measure_821 M ad R ty toR
  let g := fun x => (w.2.1 x).choose
  have u (x) : Rel G x (g x) := (w.2.1 x).choose_spec
  have r (x) : Reads C x (g x) := (read_rel w.1).mp (u x)
  refine ⟨g,C,⟨G,?_⟩,r,?_⟩
  · intro z
    rw [w.1]
    constructor
    · rintro ⟨x,y,rfl,h⟩
      exact ⟨x,by rw [reads_unique h (r x)]⟩
    rintro ⟨x,rfl⟩
    exact ⟨x,_,rfl,r x⟩
  apply (t.both (random_ae E)).mono
  rintro x ⟨p,l⟩
  obtain ⟨x',y',o,h⟩ := (b _).mp (v x _ (small_avoid s (TLe.refl _) l) (u x))
  obtain ⟨i,j⟩ := op_inj (M:=M) o
  rw [←Real.ext i,←Real.ext j] at h
  exact h p

theorem fixed_size (ad : AD M) (g : Family J) (B : Real M) (K : M.obj) :
    ∃ k, AE (fun x => ∃ W, Residual (J (join B x)) K k W) := by
  let L := fun k x => ∃ W, Residual (J (join B x)) K k W
  have d : ChoiceDef M L := by
    intro Γ A i x u v
    apply D.exR
    exact residualD (g.1.graph ((RV.const B).join v.up)) K u.up (RV.view (V.last _))
  have p : ∃ k, Positive (L k) := by
    apply Classical.byContradiction
    intro h
    have v (i) : AE (fun x => ¬L i x) := by
      intro n
      have a : Thin (L i) n := not_not.mp fun t => h ⟨i,n,t⟩
      exact a.sub fun _ m => not_not.mp m
    have l : ChoiceDef M (fun i x => ¬L i x) := fun a b => (d a b).neg
    obtain ⟨x,t⟩ := (all_fair ad l v).exists_mem
    obtain ⟨_,_,e⟩ := g.2.1 (join B x)
    obtain ⟨k,W,b⟩ := residual_exists e K
    exact t k ⟨_,b⟩
  obtain ⟨k,t⟩ := p
  obtain ⟨E,h⟩ := saturate ad (fun x => d (Num.const k) x) t
  refine ⟨k,(random_ae E).mono ?_⟩
  intro x u
  obtain ⟨y,v,r⟩ := h x u
  rw [g.2.2 _ _ (join_congr B v)]
  exact r

theorem choose_rows (ad : AD M) (g : Family J) (B : Real M) (K : M.obj) :
    ∃ (k : N M) (f : Real M → Real M) (C : Real M), Field (fun x => (f x).v) ∧
      (∀ x, Reads C x (f x)) ∧ AE (fun x => Residual (J (join B x)) K k (f x)) := by
  obtain ⟨k,h⟩ := fixed_size ad g B K
  exact ⟨k,coded_relation ad
    (fun x y => residualD (g.1.graph ((RV.const B).join x)) K (Num.const k) y) h⟩

end Labels

end Directed
