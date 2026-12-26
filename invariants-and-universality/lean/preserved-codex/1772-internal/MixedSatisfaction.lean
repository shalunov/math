import MixedRelational
/-! A family covers exactly when its actual named entries answer every
guest by a relation satisfying the raw internal tests. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Internal
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {J K : Type u} {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel r.ord)
local notation "M" => BooleanSimpleGraph B V
variable {c d : PosetRO P}


variable {m : Mode r} {a b : PosetRO P}
variable {U D T H E x y z w R : Name (PosetRO P)}


variable {W : Point P} {F : Family r J d}

/-- Only set membership, equality, and the raw graph tests are used
to say that a particular guest has an answer. -/
def Served (W : Point P) (m : Mode r) (domain family guest : N) : Prop :=
  ∃ (z U D T H E : N) (b : B), W.sees b ∧ b ≤ mem z domain ∧
    b ≤ beq guest (pair U D) ∧ b ≤ mem (pair z (pair T H)) family ∧ Raw m b U D T H E

def Relational (W : Point P) (m : Mode r) (F : Family r J d) : Prop :=
  W.sees d ∧ (∀ i, m.accepts true (F.values i).mat (F.idx.live i)) ∧
  ∀ u : Patch P m, W.sees u.extent → Served W m F.domain F.relation u.name

theorem served_iff (hd : W.sees d) (u : Patch P m) (hu : W.sees u.extent) :
    Served W m F.domain F.relation u.name ↔
      ∃ z E : N, W.sees (mem z F.domain) ∧ W.sees (u.result F z E) := by
  constructor
  · rintro ⟨z,U,D,T,H,E,b,hb,memz,guest,entry,raw⟩
    obtain ⟨z',E',h⟩ := u.chooseResult (F := F)
    have ok := W.meet (W.meet hd hb) hu
    suffices sub : d ⊓ b ⊓ u.extent ≤ ⨆ i, u.mask i ⊓ available m F (u.x i) by
      have he := W.up (sub.trans h) ok
      exact ⟨z',E',W.up (u.result_mem _ _) he,he⟩
    have idx : d ⊓ b ⊓ u.extent ≤ d ⊓ mem z F.domain :=
      le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans (inf_le_right.trans memz))
    rw [F.idx.exactMem] at idx
    refine casesOnJoin idx fun j c hc hj => ?_
    have cb := hc.trans (inf_le_left.trans inf_le_right)
    have live := hj.trans inf_le_left
    have hz := hj.trans inf_le_right
    have old := transport (pair_congr hz (same _ _)) (same _ _) (cb.trans entry)
    have target := (le_inf (le_inf (le_inf (live.trans (F.idx.bound j))
      (live.trans (F.idx.member j))) old) (live.trans (F.read j))).trans (F.law.single _ _ _)
    rw [canonicalPair_beq_eq] at target
    have ext : c ≤ ⨆ i, u.mask i := hc.trans inf_le_right
    refine casesOnJoin ext fun i a ha hi => le_iSup_of_le i (le_inf hi ?_)
    have source := chain (flipEq (ha.trans (cb.trans guest))) (hi.trans (u.name_eq i))
    rw [canonicalPair_beq_eq] at source
    have map := raw.coordinates (X := u.x i) (Y := F.values j) (ha.trans cb)
      (source.trans inf_le_left) (source.trans inf_le_right)
      (ha.trans (target.trans inf_le_left)) (ha.trans (target.trans inf_le_right))
      (hi.trans ((u.sub i).trans (u.legal i).1)) (ha.trans (live.trans (F.atValue j)))
    obtain ⟨R,hR⟩ := map
    exact le_iSup_of_le (⟨j,a,ha.trans live,R,hR⟩ : Application m F (u.x i)) le_rfl
  · rintro ⟨z,E,_,hz⟩
    obtain ⟨U,D,T,H,guest,entry,valid⟩ := u.targets (F := F) z E
    exact ⟨z,U,D,T,H,E,_,hz,u.result_mem z E,guest,entry,raw_of_truth valid⟩

theorem relational_iff : Relational W m F ↔ Realizes W m F := by
  exact ⟨fun h => ⟨h.1,h.2.1,fun u hu => (served_iff h.1 u hu).mp (h.2.2 u hu)⟩,
    fun h => ⟨h.1,h.2.1,fun u hu => (served_iff h.1 u hu).mpr (h.2.2 u hu)⟩⟩

theorem Model.relational (A : Model W) (prime : W.Prime) : A.Covers m F ↔ Relational W m F :=
  (A.covers_iff prime).trans relational_iff.symm

def NamedMinimum (W : Point P) (m : Mode r) (t : Cardinal.{u}) : Prop :=
  (∃ (J : Type u) (F : Family r J (⊤ : B)), #J = t ∧
    (∀ j, ⊤ ≤ F.idx.live j) ∧ Relational W m F) ∧
  ∀ (J : Type u) (a : B) (F : Family r J a), Relational W m F → t ≤ #J

theorem minimum {t : Cardinal.{u}} (h : Realized W m t) : NamedMinimum W m t := by
  obtain ⟨⟨J,F,e,hf,real⟩,lower⟩ := h
  exact ⟨⟨J,F,e,hf,relational_iff.mpr real⟩,fun K a G ok => lower K a G (relational_iff.mp ok)⟩

def Answer (P : Type u) [Preorder P] (m : Mode r) (t : Cardinal.{u}) : Prop :=
  SpectrumAt P m t ∧ ∀ W : Point P, NamedMinimum W m t

theorem answer {t : Cardinal.{u}} (h : ∀ a : B, a ≠ ⊥ → Exact m a t) : Answer P m t :=
  ⟨spectrumAt h,fun _ => minimum ((result_of_exact h).2.1 _)⟩
end MixedBV.Internal
end
