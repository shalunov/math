import IU1853FiniteDepth
import IU1853StrongFusion

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- A decision must persist under thinning, and must be attainable
without changing the current depth. -/
def Persistent (P : ℕ → Set BinNode → Tree → Prop) : Prop :=
  ∀ {m a T U}, P m a T → Subtree U T → P m a U

def Attainable (P : ℕ → Set BinNode → Tree → Prop) (n : ℕ) : Prop :=
  ∀ {m d : ℕ} {S T : Tree}, n ≤ d → AtDepth m d S T →
    ∃ W, Refines d W T ∧ P m (approx m S) W

/-- Thin finitely often at the same fixed depth. -/
theorem decide_finite_stems {P : ℕ → Set BinNode → Tree → Prop} {n d : ℕ}
    (hp : Persistent P) (hd : Attainable P n) (h : n ≤ d)
    {F : Set (ℕ × Set BinNode)} (hf : F.Finite) (T : Tree) :
    ∃ W, Refines d W T ∧ ∀ (m : ℕ) (S : Tree), AtDepth m d S W →
      (m,approx m S) ∈ F → P m (approx m S) W := by
  classical
  induction F, hf using Set.Finite.induction_on generalizing T with
  | empty => exact ⟨T,⟨subset_rfl,fun _ _ => rfl⟩,fun _ _ _ hf => (notMem_empty _ hf).elim⟩
  | @insert q F _ _ ih =>
    obtain ⟨V,hv,hdec⟩ := ih T
    by_cases hex : ∃ S, AtDepth q.1 d S V ∧ approx q.1 S = q.2
    · obtain ⟨S,hs,he⟩ := hex
      obtain ⟨W,hw,hwP⟩ := hd h hs
      refine ⟨W,hw.trans hv,?_⟩
      intro m X hx hm
      rcases hm with eq | hmem
      · have h₁ : m = q.1 := congrArg Prod.fst eq
        have h₂ : approx m X = q.2 := congrArg Prod.snd eq
        rw [h₂,h₁,← he]
        exact hwP
      · exact hp (hdec m X (depth_backward hx hw) hmem) hw.1
    · refine ⟨V,hv,?_⟩
      intro m X hx hm
      rcases hm with eq | hmem
      · subst q
        exact (hex ⟨X,hx,rfl⟩).elim
      · exact hdec m X hx hmem

theorem decide_one_depth {P : ℕ → Set BinNode → Tree → Prop} {n d : ℕ}
    (hp : Persistent P) (hd : Attainable P n) (h : n ≤ d) (T : Tree) :
    ∃ W, Refines d W T ∧ ∀ (m : ℕ) (S : Tree), AtDepth m d S W → P m (approx m S) W := by
  obtain ⟨W,hw,hdec⟩ := decide_finite_stems (P := P) (n := n) hp hd h
    ((finite_le_nat d).prod (finite_approximations_inside_stem d T)) T
  refine ⟨W,hw,fun m S hs => hdec m S hs ?_⟩
  obtain ⟨hl,hsub⟩ := approx_at_depth (depth_backward hs hw)
  exact ⟨hl,⟨m,S,rfl⟩,hsub⟩

/-- Simultaneous thinning over every compatible approximation of all
depths at least n, as in Todorcevic, Lemma 4.33. -/
theorem stem_fusion {P : ℕ → Set BinNode → Tree → Prop} {n : ℕ}
    (hp : Persistent P) (hd : Attainable P n) (T : Tree) :
    ∃ W, Refines n W T ∧ ∀ (m d : ℕ) (S : Tree), n ≤ d → AtDepth m d S W →
      P m (approx m S) W := by
  have step (d : ℕ) (V : Tree) : ∃ W, Refines d W V ∧ (d < n → W = V) ∧
      (n ≤ d → ∀ (m : ℕ) (S : Tree), AtDepth m d S W → P m (approx m S) W) := by
    rcases lt_or_ge d n with h|h
    · exact ⟨V,⟨subset_rfl, fun _ _ => rfl⟩,fun _ => rfl,
        fun hn => (Nat.not_le_of_gt h hn).elim⟩
    · obtain ⟨W,hw,hr⟩ := decide_one_depth (P := P) (n := n) hp hd h V
      exact ⟨W,hw,fun hlt => (Nat.not_le_of_gt hlt h).elim,fun _ => hr⟩
  choose nextTree hsub hfix hdec using step
  let X : ℕ → Tree := Nat.rec T nextTree
  have hX (d : ℕ) : Refines d (X (d+1)) (X d) := hsub d (X d)
  have he (d : ℕ) (h : d ≤ n) : X d = T := by
    induction d with
    | zero => rfl
    | succ d ih => exact (hfix d (X d) h).trans (ih (Nat.le_of_succ_le h))
  obtain ⟨W,hw⟩ := strong_fusion X hX
  refine ⟨W,he n le_rfl ▸ hw n,?_⟩
  intro m d S h hs
  have hs' := depth_backward hs ((hw (d+1)).mono (Nat.le_succ d))
  exact hp (hdec d (X d) h m S hs') (hw (d+1)).1

def Accept (O : Set Tree) (m : ℕ) (a : Set BinNode) (T : Tree) : Prop :=
  ∀ S : Tree, Subtree S T → approx m S = a → S ∈ O

def Reject (O : Set Tree) (m : ℕ) (a : Set BinNode) (T : Tree) : Prop :=
  ∀ S : Tree, Subtree S T → approx m S = a → ¬ Accept O m a S

def Decides (O : Set Tree) (m : ℕ) (a : Set BinNode) (T : Tree) : Prop :=
  Accept O m a T ∨ Reject O m a T

theorem accept_persistent (O : Set Tree) : Persistent (Accept O) :=
  fun h hu S hs => h S (hs.trans hu)

theorem reject_persistent (O : Set Tree) : Persistent (Reject O) :=
  fun h hu S hs => h S (hs.trans hu)

/-- Every compatible approximation is decided. A positive decision
uses amalgamation into the accepting subtree while fixing the depth. -/
theorem decide_all_stems (O : Set Tree) (n : ℕ) (T : Tree) :
    ∃ W, Refines n W T ∧ ∀ (m d : ℕ) (S : Tree), n ≤ d → AtDepth m d S W →
      Decides O m (approx m S) W := by
  apply stem_fusion
  · intro m a V U h hu
    exact h.imp (fun ha => accept_persistent O ha hu) (fun hr => reject_persistent O hr hu)
  intro m d S V _ hv
  by_cases he : ∃ X, Subtree X V ∧ approx m X = approx m S ∧ Accept O m (approx m S) X
  · obtain ⟨X,hx,eq,ha⟩ := he
    obtain ⟨_,R,rfl,rfl⟩ := depth_congr hv hx (approx_eq_iff.1 eq)
    obtain ⟨U,hu,hr⟩ := amalgamate V R m
    refine ⟨U,hu,Or.inl ?_⟩
    intro Y hy ey
    exact ha Y (hr Y hy (approx_eq_iff.1 (ey.trans eq.symm))) ey
  exact ⟨V,⟨subset_rfl,fun _ _ => rfl⟩,Or.inr fun X hx eq h => he ⟨X,hx,eq,h⟩⟩

#print axioms decide_finite_stems
#print axioms stem_fusion
#print axioms decide_all_stems

end InvariantsUniversality.Return.CountableSeparation.Milliken
