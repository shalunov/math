import SharpActualEMPairBridge
import SharpActualEMForcingType
import SharpActualEMUniqueTypeExtension

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {J I : V.obj → Prop} {A b i j p q : V.obj}

/-- Keep the mark and the fixed padding value in known slots, so that
the defining formulas see exactly their original environments. -/
private def emNamedEnv (V : ZFCModel.{0}) (A b i j : V.obj) (u : Nat → V.obj) :=
  push A (push V.empty (push b (push i (push j u))))

private theorem emNamedInsert {x : V.obj} {u : Nat → V.obj}
    (base : ∀ φ, sharpClassSat V.mem I (emNamedEnv V A b i j u) φ ↔
      sharpClassSat V.mem I (emNamedEnv V A b p q u) φ)
    (xc : I x) (name : x = A ∨ ∃ ψ : Formula, ∀ z, I z →
      (sharpClassSat V.mem I (push z (V.env V.empty)) ψ ↔ z = x)) :
    ∀ φ, sharpClassSat V.mem I (emNamedEnv V A b i j (push x u)) φ ↔
      sharpClassSat V.mem I (emNamedEnv V A b p q (push x u)) φ := by
  have defn : ∃ θ : Formula, ∀ r t z, I z →
      (sharpClassSat V.mem I (push z (emNamedEnv V A b r t u)) θ ↔ z = x) := by
    rcases name with rfl|⟨ψ,hψ⟩
    · exact ⟨.eq 0 1,fun _ _ _ _ => Iff.rfl⟩
    · let ρ := push 0 (fun _ => 2)
      refine ⟨sharpRename ρ ψ,fun r t z zc => ?_⟩
      have slots : push z (emNamedEnv V A b r t u) ∘ ρ = push z (V.env V.empty) := by
        funext n
        cases n <;> rfl
      rw [sharp_actual_em_rename_sat,slots]
      exact hψ z zc
  obtain ⟨θ,read⟩ := defn
  have lift := sharp_actual_em_unique_type_extend V.mem I I _ _ θ x x base xc xc
    ((read i j x xc).mpr rfl) ((read p q x xc).mpr rfl)
    (fun z zc => (read i j z zc).mp) (fun z zc => (read p q z zc).mp)
  let rot := push 1 (push 2 (push 3 (push 4 (push 5 (push 0 (fun n => n+6))))))
  have slots (r t : V.obj) :
      push x (emNamedEnv V A b r t u) ∘ rot = emNamedEnv V A b r t (push x u) := by
    funext n
    rcases n with _|_|_|_|_|_|n <;> rfl
  intro φ
  have same := lift (sharpRename rot φ)
  rw [sharp_actual_em_rename_sat,sharp_actual_em_rename_sat,slots,slots] at same
  exact same

/-- Extend the type of a moving pair by an arbitrary sequence of
individually named parameters. Each probe uses only a finite prefix,
and the defining formulas need no uniform enumeration. -/
theorem sharp_actual_em_good_named_pair
    (ord : ∀ x, J x → V.Ordinal x) (good : goodAt V I J (fun x => x = A))
    (bi : V.mem b i) (ji : J i) (jj : J j) (jp : J p) (jq : J q)
    (ij : V.mem i j) (later' : V.mem j p) (pq : V.mem p q)
    (v : Nat → V.obj) (named : ∀ n, v n = A ∨ ∃ ψ : Formula, ∀ x, I x →
      (sharpClassSat V.mem I (push x (V.env V.empty)) ψ ↔ x = v n))
    (vc : ∀ n, I (v n)) (empty : I V.empty) (ei : V.mem V.empty i) :
    ∀ φ, sharpClassSat V.mem I (push b (push i (push j v))) φ ↔
      sharpClassSat V.mem I (push b (push p (push q v))) φ := by
  let pair (r t : V.obj) (a : Fin 2) := if a.val = 0 then r else t
  have ip := (ord _ jp).1 _ later' _ ij
  have iq := (ord _ jq).1 _ pq _ ip
  have nt (r : V.obj) (jr : J r) (ir : V.mem i r) : ¬ V.mem r i :=
    fun ri => IU16410.not_self V _ ((ord _ jr).1 _ ir _ ri)
  have lt {r t : V.obj} (jr : J r) (jt : J t) (ri : ¬ V.mem r i) (ti : ¬ V.mem t i)
      (rt : V.mem r t) : later V J i (pair r t) := by
    constructor
    · intro a
      unfold pair
      split
      · exact ⟨jr,ri⟩
      · exact ⟨jt,ti⟩
    · intro a c ac
      have az : a.val = 0 := by omega
      have cz : c.val ≠ 0 := by omega
      simp only [pair,ite_eq_left az,ite_eq_right cz]
      exact rt
  have left := lt ji jj (IU16410.not_self V _) (nt _ jj ij) ij
  have right := lt jp jq (nt _ jp ip) (nt _ jq iq) pq
  have finite (k : Nat) (u : Nat → V.obj) (uc : ∀ n, I (u n))
      (pad : ∀ n, k ≤ n → u n = V.empty)
      (names : ∀ n, n < k → u n = A ∨ ∃ ψ : Formula, ∀ x, I x →
        (sharpClassSat V.mem I (push x (V.env V.empty)) ψ ↔ x = u n)) :
      ∀ φ, sharpClassSat V.mem I (emNamedEnv V A b i j u) φ ↔
        sharpClassSat V.mem I (emNamedEnv V A b p q u) φ := by
    induction k generalizing u with
    | zero =>
      refine good i ji 2 _ _ left right _ _ ?_
      intro n
      rcases n with _|_|_|_|_|n
      · exact .inl ⟨rfl,.inl rfl⟩
      · exact .inl ⟨rfl,.inr ei⟩
      · exact .inl ⟨rfl,.inr bi⟩
      · exact .inr ⟨⟨0,by decide⟩,rfl,rfl⟩
      · exact .inr ⟨⟨1,by decide⟩,rfl,rfl⟩
      · exact .inl ⟨rfl,.inr (show V.mem (u n) i from (pad n (Nat.zero_le _)).symm ▸ ei)⟩
    | succ k ih =>
      have prior := ih (fun n => u (n+1)) (fun n => uc (n+1))
        (fun n hn => pad _ (Nat.succ_le_succ hn)) (fun n hn => names _ (Nat.succ_lt_succ hn))
      have ext := emNamedInsert prior (uc 0) (names 0 (Nat.zero_lt_succ _))
      have eta : push (u 0) (fun n => u (n+1)) = u := by funext n; cases n <;> rfl
      rw [eta] at ext
      exact ext
  intro φ
  obtain ⟨k,support⟩ := sharp_actual_em_class_slots V φ
  let u (n : Nat) := if n < k then v n else V.empty
  have uc (n : Nat) : I (u n) := by
    unfold u
    split
    · exact vc _
    · exact empty
  have equiv := finite k u uc (fun n hn => ite_eq_right (Nat.not_lt.mpr hn))
    (fun n hn => by rw [show u n = v n from ite_eq_left hn]; exact named n)
    (sharpRename (fun n => n+2) φ)
  have proj (r t : V.obj) :
      emNamedEnv V A b r t u ∘ (fun n => n+2) = push b (push r (push t u)) := rfl
  rw [sharp_actual_em_rename_sat,sharp_actual_em_rename_sat,proj,proj] at equiv
  have clip (r t : V.obj) :
      sharpClassSat V.mem I (push b (push r (push t v))) φ ↔
      sharpClassSat V.mem I (push b (push r (push t u))) φ := by
    apply support
    intro n hn
    rcases n with _|_|_|n
    · rfl
    · rfl
    · rfl
    · exact (ite_eq_left (show n < k by omega)).symm
  exact (clip i j).trans (equiv.trans (clip p q).symm)

end IU13B2.Dyadic.InternalTree.Loom
