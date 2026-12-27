import IU13BDenseNames

/-! The quotient filter meets every dense set of the second poset
belonging to the actual extension by the projected first generic. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}

def Allowed (M : Z) (b : Second) := ∀ x ∈ b.H, tape x ∈ M
def imageFilter (L : Set R) : Set Second := SecondOf '' L
  where SecondOf (p : R) := p.b

structure SecondGeneric (M : Z) (F : C → C) (J : Set Second) : Prop where
  legal : ∀ b ∈ J, Allowed M b
  nonempty : J.Nonempty
  directed : ∀ p ∈ J, ∀ q ∈ J, ∃ t ∈ J, t.Ext F p ∧ t.Ext F q
  upward : ∀ p ∈ J, ∀ q, Allowed M q → p.Ext F q → q ∈ J
  meets : ∀ D ∈ M, (∀ p, Allowed M p → ∃ q, Allowed M q ∧ q.Ext F p ∧ sndCode q ∈ D) →
    ∃ q ∈ J, sndCode q ∈ D

theorem finite_cover {S : Stock} {L : Set R} (f : S.Meets L) (H : Finset C)
    (h : ∀ x ∈ H, S.Old x) : ∃ p ∈ L, H ⊆ p.b.H := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    obtain ⟨p,hp,_⟩ := f.long 0
    exact ⟨p,hp,Finset.empty_subset _⟩
  | @insert a H _ ih =>
    obtain ⟨p,hp,l⟩ := ih (fun _ k => h _ (Finset.mem_insert_of_mem k))
    obtain ⟨q,hq,m⟩ := f.commit a (h _ (Finset.mem_insert_self _ _))
    obtain ⟨r,hr,u,v⟩ := f.directed hp hq
    exact ⟨r,hr,Finset.insert_subset (v.2.2.1 m) (fun _ k => u.2.2.1 (l k))⟩

theorem cpair {S : Stock} {p : R} (h : p ∈ S.pool) :
    pair (graph p.a) (sndCode p.b) ∈ carrier number S := in_carrier number h

variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
    {hc : carrier number (stock A B U V) ∈ M}
    {ho : order number (stock A B U V) ∈ M} {G : Set (poset number P hc ho).Conditions}

set_option maxHeartbeats 400000 in
theorem second_generic (H : ModelsCuts M) (C₂ : ModelsSeparation M) (sep : Separates M)
    (hg : Generic (poset number P hc ho) G) :
    SecondGeneric (extension P (project P (liftFilter G)))
      (g (generic_meets B H U.omega_mem hg).stream) (imageFilter (liftFilter G)) := by
  let Q := poset number P hc ho
  let L := liftFilter G
  let K := project P L
  let W := extension P K
  let S := stock A B U V
  let f : S.Meets L := generic_meets B H U.omega_mem hg
  let F := g f.stream
  have kg : Generic P K := project_generic H hg
  obtain ⟨p₀,_⟩ := kg.nonempty
  have old (x : C) : tape x ∈ W ↔ S.Old x :=
    (no_new_real P A B U C₂ kg (tape_subset x)).trans (old_iff P A B U V p₀ x)
  have legal (p : R) (hp : p ∈ L) : Allowed W p.b := fun x hx =>
    (old x).mpr ⟨p.a,f.old hp,p.ok x hx⟩
  have across (p : R) (hp : p ∈ L) (b : Second) (sub : b.H ⊆ p.b.H) :
      ∀ x ∈ b.H, F x = p.a.total x := fun x hx => (f.on_commitment hp (sub hx)).1
  have cover (q : Second) (l : Allowed W q) : ∃ r ∈ L, q.H ⊆ r.b.H :=
    finite_cover f q.H (fun x hx => (old x).mp (l x hx))
  change SecondGeneric W F (imageFilter L)
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    exact legal _ hp
  · obtain ⟨p,hp,_⟩ := f.long 0
    exact ⟨p.b,p,hp,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,u,v⟩ := f.directed hp hq
    exact ⟨r.b,⟨r,hr,rfl⟩,u.2.change (fun x h => (f.on_commitment hp h).1.symm),
      v.2.change (fun x h => (f.on_commitment hq h).1.symm)⟩
  · rintro _ ⟨p,hp,rfl⟩ q _ u
    let r : R := ⟨p.a,q,fun x h => p.ok _ (u.2.1 h)⟩
    have k : p.Ext r := ⟨First.ext_id _,u.change (across p hp q u.2.1)⟩
    exact ⟨r,f.up hp (show p.a ∈ S.A from f.old hp) k,rfl⟩
  · intro D hD dense
    obtain ⟨τ,hτ,_,eq⟩ := (mem_extension P K D).mp hD
    obtain ⟨Y,hy,spec⟩ := pull_name P B sep hc hτ
    obtain ⟨u,hu,dec⟩ := decide_set B sep hg hy
    obtain ⟨p,ep⟩ := mem_range.mp u.property
    have pu : (⟨code number p.val,in_carrier number p.property⟩ : Q.Conditions) = u := Subtype.ext ep
    have hp : p.val ∈ L := ⟨p.property,pu.symm ▸ hu⟩
    let a : P.Conditions := ⟨graph p.val.a,p.property⟩
    have ka : a ∈ K := ⟨p.val,hp,fun _ h => h⟩
    rcases dec with hit|avoid
    · have m : sndCode p.val.b ∈ M := (parts P (P.down hc (@cpair S p.val p.property))).2
      have w := (spec a (sndCode p.val.b) (@cpair S p.val p.property)).mp
        (show code number p.val ∈ Y by rw [ep]; exact hit)
      have k := (ground_atomic_mem P B kg (checkName_mem P (B.checkFragment P) m) hτ).mpr
        ⟨a,ka,w⟩
      rw [val_checkName P K kg.nonempty,← eq] at k
      exact ⟨p.val.b,⟨_,hp,rfl⟩,k⟩
    obtain ⟨b,hb,v,d⟩ := dense p.val.b (legal _ hp)
    obtain ⟨r,hr,sub⟩ := cover b hb
    let t : R := ⟨r.a,b,fun _ h => r.ok _ (sub h)⟩
    have mt : t ∈ S.pool := show r ∈ S.pool from f.old hr
    have mb : sndCode b ∈ M := (parts P (P.down hc (@cpair S t mt))).2
    have w := ground_atomic_mem P B kg (checkName_mem P (B.checkFragment P) mb) hτ
    rw [val_checkName P K kg.nonempty,← eq] at w
    obtain ⟨q,hq,hforce⟩ := w.mp d
    obtain ⟨w₀,hw₀,le⟩ := hq
    obtain ⟨w₁,hw₁,l₁,l₂⟩ := f.directed hr hw₀
    obtain ⟨w₂,hw₂,l₃,l₄⟩ := f.directed hw₁ hp
    let z : R := ⟨w₂.a,b,fun _ h => w₂.ok _ (l₃.2.2.1 (l₁.2.2.1 (sub h)))⟩
    have hz : z ∈ S.pool := show w₂ ∈ S.pool from f.old hw₂
    have ext : z.Ext p.val :=
      ⟨l₄.1,v.change (across _ hp _ (fun _ h => h))⟩
    have key := (order_iff number hz p.property).mpr ext
    rw [ep] at key
    let a₂ : P.Conditions := ⟨graph w₂.a,f.old hw₂⟩
    have l : P.le a₂ q := (A.order _ _).mpr (fun _ h =>
      graph_ext.mpr l₃.1 (graph_ext.mpr l₂.1 (le h)))
    have m : pair a₂.val (sndCode b) ∈ carrier number S := @cpair S z hz
    have hit := (spec a₂ (sndCode b) m).mpr (atomicForcesMem_mono l hforce)
    exact (avoid ⟨code number z,in_carrier number hz⟩ key hit).elim

end IU13B.Factor
