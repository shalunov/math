import IU13BOffers

/-! A whole second-stage antichain in the first extension is already a
ground set. One condition of the actual first filter fixes all labels
on all commitments appearing in it. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}


def Compatible (W : Z) (F : C → C) (b c : Second) :=
  ∃ t, Allowed W t ∧ t.Ext F b ∧ t.Ext F c

def Anti (W : Z) (F : C → C) (Y : Z) : Prop :=
  Y ⊆ seconds W ∧ ∀ b c, sndCode b ∈ Y → sndCode c ∈ Y → Compatible W F b c → b = c

def Predense (W : Z) (F : C → C) (Y : Z) : Prop :=
  ∀ b, Allowed W b → ∃ c, sndCode c ∈ Y ∧ Compatible W F b c

def Covers (a : Assignment) (Y : Z) : Prop :=
  ∀ b, sndCode b ∈ Y → ∀ x ∈ b.H, a.val x ≠ none

theorem Anti.same {W Y : Z} {F : C → C} (a : Anti W F Y)
    {b c : Second} (m : sndCode b ∈ Y) (n : sndCode c ∈ Y) (e : idOf b.s = idOf c.s) :
    b = c := by
  classical
  have t := id_inj e
  apply a.2 b c m n
  let r : Second := ⟨b.s,b.H ∪ c.H⟩
  have l : Allowed W r := fun x h => (Finset.mem_union.mp h).elim
    (second_iff.mp (a.1 m) x) (second_iff.mp (a.1 n) x)
  refine ⟨_,l,⟨le_rfl,Finset.subset_union_left,fun _ _ => rfl,
    fun _ h k => (Nat.not_lt.mpr h k).elim⟩,?_⟩
  have f : r.s = c.s := t
  exact ⟨le_of_eq (congrArg Stem.len f.symm),Finset.subset_union_right,
    fun j _ => congrArg (fun s : Stem => s.pad j) f,
    fun _ h k => (Nat.not_lt.mpr h (f ▸ k)).elim⟩

namespace Form
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
def restrict : Formula :=
  (fun (a x y z : Tm) => both (member (op a z) x) (member (op a z) y))
    (bound 0) (bound 1) (bound 2) (bound 3) 4
theorem restrict_ok : restrict.Scoped 4 := by decide
end Form

variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
  {K : Set P.Conditions} {F : C → C}
variable {hc : carrier number (stock A B U V) ∈ M} {ho : order number (stock A B U V) ∈ M}
  {D : Z}

theorem true_offer (hc : carrier number (stock A B U V) ∈ M)
    (H : ModelsSeparation M) (hg : Generic P K) (u : Align P K F)
    {τ : Z} (ht : τ ∈ M) (b : Second) (l : Allowed (extension P K) b)
    (h : sndCode b ∈ val P K τ) :
    ∃ p ∈ K, Offers P τ p (idOf b.s) := by
  obtain ⟨t,k,rfl⟩ := legal_to A B U H hg u l
  have v := k.choose_spec
  have m := (parts P (P.down hc (@cpair (stock A B U V) t k.choose))).2
  have a := ground_atomic_mem P B hg (checkName_mem P (B.checkFragment P) m) ht
  rw [val_checkName P K hg.nonempty] at a
  obtain ⟨p,hp,j⟩ := a.mp h
  obtain ⟨q,hq,l₁,l₂⟩ := hg.directed v hp
  obtain ⟨c,_,e⟩ := extract A hq
  have ext : c.Ext t.a := graph_ext.mp (by rw [e]; exact (A.order _ _).mp l₁)
  exact ⟨_,hq,⟨c,t.b,fun _ d => stronger ext (t.ok _ d)⟩,e,rfl,atomicForcesMem_mono l₂ j⟩

theorem old_anti (hc : carrier number (stock A B U V) ∈ M)
    (H : ModelsSeparation M) (sep : Separates M) (hg : Generic P K) (u : Align P K F)
    {Y : Z} (hy : Y ∈ extension P K) (a : Anti (extension P K) F Y) :
    Y ∈ M ∧ ∃ b, Carries P K b ∧ Covers b Y := by
  obtain ⟨τ,ht,_,rfl⟩ := (mem_extension P K Y).mp hy
  let S := stock A B U V
  obtain ⟨p,hp,s⟩ := all_offers hc sep hg ht
  obtain ⟨b,kb,eb⟩ := extract A hp
  have pick (t : Second) (m : sndCode t ∈ val P K τ) :
      ∃ r : R, graph r.a = p.val ∧ r.b = t ∧
        AtomicForcesMem P p (checkName P (sndCode t)) τ := by
    have l := second_iff.mp (a.1 m)
    obtain ⟨r,g,e,f⟩ := s _ (mem_omegaSet (number t.s)) (true_offer hc H hg u ht _ l m)
    have j : r ∈ S.pool := show graph r.a ∈ P.carrier by rw [g]; exact p.property
    have w := (parts P (P.down hc (@cpair S r j))).2
    have q := (ground_atomic_mem P B hg (checkName_mem P (B.checkFragment P) w) ht).mpr ⟨p,hp,f⟩
    rw [val_checkName P K hg.nonempty] at q
    have d := a.same q m e
    exact ⟨r,g,d,by rw [← d]; exact f⟩
  have cov : Covers b (val P K τ) := by
    intro t m
    obtain ⟨r,g,rfl,_⟩ := pick _ m
    rw [graph_inj (eb.trans g.symm)]
    exact r.ok
  obtain ⟨L,hL,f⟩ := pull_name P B sep hc ht
  have cv : Params M [L,carrier number S,p.val] :=
    cons (cons (cons (by simp [Params]) (P.down P.carrier_mem p.property)) hc) hL
  have base := B.checkFragment P
  have hX := base.sUnion (base.sUnion hc)
  have cut' : DecisionFormula.Separate M (sUnion (sUnion (carrier number S)))
      (fun z => pair p.val z ∈ carrier number S ∧ pair p.val z ∈ L) :=
    cut P B sep _ cv _ Form.restrict_ok hX
  obtain ⟨D,hD,d⟩ := cut'
  have eq : val P K τ = D := by
    apply ZFSet.ext
    intro z
    constructor
    · intro m
      obtain ⟨t,rfl⟩ := mem_range.mp (a.1 m)
      obtain ⟨r,g,e,v⟩ := pick _ m
      have j : r ∈ S.pool := show graph r.a ∈ P.carrier by rw [g]; exact p.property
      have y := @cpair S r j
      rw [g,e] at y
      exact (d _ (P.down hX (snd_bound y))).mpr ⟨snd_bound y,y,(f p _ y).mpr v⟩
    · intro m
      have w := P.down hD m
      obtain ⟨l,v⟩ := ((d _ w).mp m).2
      have h := (ground_atomic_mem P B hg (checkName_mem P base w) ht).mpr
        ⟨p,hp,(f p _ l).mp v⟩
      rwa [val_checkName P K hg.nonempty] at h
  exact ⟨eq.symm ▸ hD,_,kb,cov⟩

end IU13B.Factor
