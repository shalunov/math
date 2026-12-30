import SharpActualEMCofinalTypes
import SharpActualEMWordSection
import SharpActualEMWordUniform
import SharpActualEMWordSequence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Two literal diagrams on precisely the same words. Every fixed
ordinal at most γ and the whole mark are available as constants. -/
def sharpEMWordRows (V : ZFCModel.{0}) (B γ σ τ L R i a W U g Fixed Key Words Z α Y : V.obj) : Prop :=
  sharpEMPairedRows V B γ σ τ i a W U g ∧
  (¬ ∃ z, V.mem z a ∧ a = V.succ z) ∧ V.mem V.omega a ∧
  V.sub Z W ∧ V.sub Z U ∧
  (V.Map g V.omega Z ∧ SharpEMMount V V.omega g γ B Fixed Key Words Z α Y) ∧
  (∃ C E S, sharpEMTicketFrame V B W C E S ∧ (V.Map α Words Y ∧ sharpEMWordSection V C Words S α L)) ∧
  ∃ C E S, sharpEMTicketFrame V B U C E S ∧ (V.Map α Words Y ∧ sharpEMWordSection V C Words S α R)

def sharpEMWordPoint (V : ZFCModel.{0}) (B w i : V.obj) : Prop :=
  ∃ γ d h e σ τ L R a W U g Fixed Key Words Z α Y,
    w = V.ordered γ d ∧ d = V.ordered h e ∧ h = V.ordered σ τ ∧ e = V.ordered L R ∧
    sharpEMWordRows V B γ σ τ L R i a W U g Fixed Key Words Z α Y

theorem sharp_actual_em_uniform_word_rows (b j s t l r i a w u g f k d z x y : Nat) :
    sharpEMUniform (fun V v => sharpEMWordRows V (v b) (v j) (v s) (v t) (v l) (v r) (v i)
      (v a) (v w) (v u) (v g) (v f) (v k) (v d) (v z) (v x) (v y)) := by
  have wa : sharpEMUniform (fun V v => V.mem V.omega (v a)) := by
    have e : sharpEMUniform (fun V v => ∃ q, q = V.omega ∧ V.mem q (v a)) := by
      apply sharpEMUniform.some
      exact (sharpEMUniform.uni_em_ticket_omega_def 0).both (sharpEMUniform.atom 0 (a+1))
    exact e.congr fun _ _ => ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩
  unfold sharpEMWordRows
  repeat first | exact wa | apply sharp_actual_em_uniform_paired_rows
               | apply sharp_actual_em_uniform_word_mount | apply sharp_actual_em_uniform_word_section
               | apply sharpEMUniform.uni_em_ticket_frame_def | apply sharpEMUniform.sub
               | apply sharpEMUniform.atom | apply sharpEMUniform.succEq | apply sharpEMUniform.both
               | apply sharpEMUniform.neg | apply sharpEMUniform.some

theorem sharp_actual_em_uniform_word_point (b w i : Nat) :
    sharpEMUniform (fun V v => sharpEMWordPoint V (v b) (v w) (v i)) := by
  unfold sharpEMWordPoint
  repeat first | apply sharp_actual_em_uniform_word_rows | apply sharpEMUniform.orderedEq
               | apply sharpEMUniform.both | apply sharpEMUniform.some

variable {V : ZFCModel.{0}} {B γ σ τ i a W U g Fixed Key Words Z α Y L R : V.obj}

theorem sharp_actual_em_word_rows_iff :
    sharpEMWordPoint V B (V.ordered γ (V.ordered (V.ordered σ τ) (V.ordered L R))) i ↔
      ∃ a W U g Fixed Key Words Z α Y, sharpEMWordRows V B γ σ τ L R i a W U g Fixed Key Words Z α Y := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,f,h,k,p⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) f
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) k
    exact ⟨_,_,_,_,_,_,_,_,_,_,p⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,p⟩
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,p⟩

theorem sharp_actual_em_word_point_left
    (h : sharpEMWordPoint V B (V.ordered γ (V.ordered (V.ordered σ τ) (V.ordered L R))) i) :
    sharpEMPoint V B (V.ordered γ σ) i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,_⟩ := sharp_actual_em_word_rows_iff.mp h
  exact sharp_actual_em_paired_point_left (sharp_actual_em_paired_rows_iff.mpr ⟨_,_,_,_,p⟩)

theorem sharp_actual_em_word_rows (q : sharpEMPairedRows V B γ σ τ i a W U g)
    (lim : ¬ ∃ z, V.mem z a ∧ a = V.succ z) (wa : V.mem V.omega a) :
    ∃ L R Fixed Key Words Z α Y, sharpEMWordRows V B γ σ τ L R i a W U g Fixed Key Words Z α Y := by
  have orig := q
  obtain ⟨_,_,⟨_,C,E,S,f,l,_⟩,⟨tr,bu,_,_⟩,D,F,T,t,r,_⟩ := q
  have gu := (pair_domain r.1 r.2.2.1).2
  obtain ⟨Fixed,Key,Words,Z,α,Y,zu,_,_,_,gz,m⟩ := sharp_actual_em_mount_at_seed tr gu bu r.1
  have zw : V.sub Z W := by
    intro x xz
    rcases (m.seed _).mp xz with xf|⟨j,jw,rfl⟩
    · rcases (m.names _).mp xf with xg|rfl
      · have gw := (pair_domain l.1 l.2.2.1).2
        rcases (V.mem_succ _ _).mp xg with h|rfl
        · obtain ⟨oa,K,_,ticket,rfl,_,_⟩ := f.1
          have stages := sharp_actual_em_history_stages oa ticket.levels
          obtain ⟨_,_,rfl,fm,_⟩ := ticket.levels
          exact (stages a ((V.mem_succ _ _).mpr (.inr rfl)) _
            (fm.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2).1 _ gw _ h
        · exact gw
      · exact (pair_domain l.1 l.2.1).2
    · exact (l.1.2 _ jw).1
  obtain ⟨L,ls⟩ := sharp_actual_em_word_section m.mounted C S
  obtain ⟨R,rs⟩ := sharp_actual_em_word_section m.mounted D T
  exact ⟨_,_,_,_,_,_,_,_,orig,lim,wa,zw,zu,⟨gz,m⟩,⟨_,_,_,f.2,m.mounted,ls⟩,_,_,_,t,m.mounted,rs⟩

end IU13B2.Dyadic.InternalTree.Loom
