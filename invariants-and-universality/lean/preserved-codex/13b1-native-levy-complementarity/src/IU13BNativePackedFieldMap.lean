import IU13BNativeSynchronizedStep

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

inductive PackedField
  | level | left | right | witness | base | section | rank

def PackedField.field (c : PackedField) (p : PackedTrack M) : M.obj :=
  match c with
  | .level => p.n
  | .left => p.l
  | .right => p.r
  | .witness => p.z
  | .base => p.a
  | .section => p.x
  | .rank => p.g

def PackedFieldCode (M : ZFCModel.{0}) (c : PackedField) (s y : M.obj) :=
  ∃ n l r z a x g, s = PackNode M n l r z a x g ∧
    y = c.field (⟨n,l,r,z,a,x,g⟩ : PackedTrack M)

theorem packed_field_code_iff (c : PackedField) (p : PackedTrack M) (y : M.obj) :
    PackedFieldCode M c p.code y ↔ y = c.field p := by
  constructor
  · rintro ⟨n,l,r,z,a,x,g,eq,h⟩
    have e : p = (⟨n,l,r,z,a,x,g⟩ : PackedTrack M) := PackedTrack.code_inj eq
    exact e.symm ▸ h
  · exact fun h => ⟨_,_,_,_,_,_,_,rfl,h⟩

theorem packed_field_code_definable (M : ZFCModel.{0}) (c : PackedField) (s y : Nat) :
    M.D (fun i => PackedFieldCode M c (i s) (i y)) := by
  unfold PackedFieldCode
  apply D.some; apply D.some; apply D.some; apply D.some; apply D.some; apply D.some; apply D.some
  apply D.both
  · exact pack_node_definable M (s+7) 6 5 4 3 2 1 0
  cases c <;> unfold PackedField.field <;> sets16410

/-- The packed coordinates of an internal chain are represented by
actual model maps, with no appeal to external dependent choice. -/
theorem packed_field_map {S T A κ : M.obj} (f : M.Map S M.omega T)
    (tt : PackedTracks M κ T) (c : PackedField)
    (bound : ∀ p : PackedTrack M, M.mem p.code T → p.ok κ → M.mem (c.field p) A) :
    ∃ F, M.Map F M.omega A ∧
      ∀ n, M.mem n M.omega → ∀ p : PackedTrack M, p.code = M.app S n → M.app F n = c.field p := by
  obtain ⟨F,r⟩ := M.relate M.omega A (M.env S)
    (fun s => ∃ a, M.atPair (s 2) (s 0) a ∧ PackedFieldCode M c a (s 1))
    (by apply D.some
        apply D.both
        · sets16410
        exact packed_field_code_definable M c 0 2)
  change M.Rel M.omega A F (fun n y => ∃ a, M.atPair S n a ∧ PackedFieldCode M c a y) at r
  obtain ⟨fm,fr⟩ := r.map (by
    intro n nw
    obtain ⟨p,eq,ok⟩ := tt _ (f.2 _ nw).1
    have hc := (bound p (eq ▸ (f.2 _ nw).1) ok)
    refine ⟨_,hc,⟨_,(f.2 _ nw).2,eq.symm ▸ (packed_field_code_iff c p _).mpr rfl⟩,?_⟩
    rintro a _ ⟨q,sq,read⟩
    rw [←map_at f sq,eq] at read
    exact (packed_field_code_iff c p a).mp read)
  refine ⟨F,fm,?_⟩
  intro n nw p pS
  obtain ⟨o,so,read⟩ := fr _ nw
  rw [←map_at f so,←pS] at read
  exact (packed_field_code_iff c p _).mp read

theorem packed_bit_bound {n v : M.obj} (nw : M.mem n M.omega) (sub : M.sub v n) :
    M.mem v (M.power M.omega) :=
  (M.laws.power_spec _ _).mpr (fun i hi => M.omega_ord.1 _ nw i (sub i hi))

theorem packed_rank_bound {κ n g P : M.obj} (p : M.Product M.omega κ P)
    (nw : M.mem n M.omega) (m : M.Map g n κ) : M.mem g (M.power P) := by
  apply (M.laws.power_spec _ _).mpr
  intro e eg
  obtain ⟨i,hi,rfl⟩ := m.1 _ eg
  exact (p _).mpr ⟨_,_,M.omega_ord.1 _ nw _ hi,(m.2 _ hi).1,rfl⟩

end IU13B1.NativeProjection

