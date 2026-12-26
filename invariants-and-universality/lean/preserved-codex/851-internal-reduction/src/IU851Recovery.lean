import IU851Transport

open IU16410 IU823FO
noncomputable section
namespace IU851
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1300000

def BinaryLaw (M : Model.{u}) (Y κ : M.obj) :=
  Probability M Y (fun A => M.sub A Y) κ ∧
    ∀ A, M.sub A Y → read M κ A = M.empty ∨ read M κ A = M.one

def fullSets (M : Model.{u}) (Y κ : M.obj) :=
  Cut M (M.power Y) fun A => read M κ A = M.one

theorem fullSets_spec (Y κ A : M.obj) :
    M.mem A (fullSets M Y κ) ↔ M.sub A Y ∧ read M κ A = M.one := by
  unfold fullSets
  rw [cut_spec _ (((V.const κ).rd (V.root M)).eq (V.const M.one)),M.power_spec]

private theorem tm0 (i : N M) : times M i 0 = 0 :=
  iter_zero _ (show Step (fun _ j => plus j i) from fun _ j => j.add (Num.const _))
private theorem tmS (i j : N M) : times M i (S j) = plus (times M i j) i :=
  iter_succ _ (show Step (fun _ k => plus k i) from fun _ k => k.add (Num.const _)) j

/-- Both summands equal to 1 would put the rational 1 strictly below
the sum. The internal witnesses for the two summands are 2/3, 2/3. -/
theorem impossible_add (M : Model.{u}) : ¬ Adds M M.one M.one M.one := by
  rintro (a|b|⟨_,_,h⟩)
  · exact one_ne_zero M a.1
  · exact one_ne_zero M b.1
  have lt : Below M M.one (S 0) (S 0) := by
    apply (h (S 0) (S 0) (sn 0)).mpr
    refine ⟨S (S 0),S (S (S 0)),S (S 0),S (S (S 0)),sn _,sn _,
      .inl ⟨rfl,IU823FO.next _⟩,.inl ⟨rfl,IU823FO.next _⟩,?_⟩
    simp only [tmS,tm0,p0,ps,ss]
    exact ltS.mpr (zle _)
  exact lt.elim (fun h => ir _ h.2) (fun h => h.1 rfl)

theorem binary_split {Y κ : M.obj} (h : BinaryLaw M Y κ) {A B : M.obj}
    (ha : M.sub A Y) (hb : M.sub B Y) (dis : ∀ t, M.mem t A → ¬ M.mem t B) :
    (read M κ (cup M A B) = M.one ↔ read M κ A = M.one ∨ read M κ B = M.one) ∧
    ¬ (read M κ A = M.one ∧ read M κ B = M.one) := by
  have v := h.1.add A B ha hb dis
  have u : M.sub (cup M A B) Y := fun t ht => ((mem_cup A B t).mp ht).elim (ha t) (hb t)
  rcases h.2 B hb with b|b
  · have w := plus_zero_unique v b
    simp [w,b,Ne.symm (one_ne_zero M)]
  rcases h.2 A ha with a|a
  · have e : read M κ (cup M A B) = read M κ B := by
      rcases v with ⟨_,z⟩|⟨z,_⟩|⟨z,_⟩
      · exact z
      · exact (one_ne_zero M (b.symm.trans z)).elim
      · exact (z a).elim
    simp [e,a,b,Ne.symm (one_ne_zero M)]
  exfalso
  rcases h.2 _ u with c|c
  · rw [c] at v
    exact one_ne_zero M (a.symm.trans (add_to_zero (h.1.values _ ha) (h.1.values _ hb) v))
  · rw [a,b,c] at v
    exact impossible_add M v

theorem binary_partition {Y κ : M.obj} (h : BinaryLaw M Y κ) {A B : M.obj}
    (ab : M.sub A B) (hb : M.sub B Y) :
    (read M κ B = M.one ↔ read M κ A = M.one ∨ read M κ (compl M B A) = M.one) ∧
    ¬ (read M κ A = M.one ∧ read M κ (compl M B A) = M.one) := by
  have ha : M.sub A Y := fun x hx => hb _ (ab x hx)
  have hc : M.sub (compl M B A) Y :=
    fun x hx => hb x ((mem_compl _ _ x).mp hx).1
  have hc' := binary_split h ha hc (fun x hx hn => ((mem_compl _ _ x).mp hn).2 hx)
  have e : cup M A (compl M B A) = B := by
    apply M.ext
    intro x
    rw [mem_cup,mem_compl]
    constructor
    · intro t; exact t.elim (ab x) And.left
    intro t
    by_cases a : M.mem x A
    · exact .inl a
    · exact .inr ⟨t,a⟩
  rwa [e] at hc'

theorem binary_ultra {Y κ : M.obj} (h : BinaryLaw M Y κ) :
    Ultra M Y (fullSets M Y κ) := by
  have yy : M.sub Y Y := fun _ e => e
  refine ⟨fun A ha => (M.power_spec Y A).mpr ((fullSets_spec _ _ A).mp ha).1,
    (fullSets_spec _ _ _).mpr ⟨yy,h.1.one⟩,?_,?_,?_,?_⟩
  · intro a
    exact one_ne_zero M (((fullSets_spec _ _ _).mp a).2.symm.trans h.1.zero)
  · intro A B a ab b
    exact (fullSets_spec _ _ _).mpr ⟨b,
      (binary_partition h ab b).1.mpr (.inl ((fullSets_spec _ _ _).mp a).2)⟩
  · intro A B ha hb
    obtain ⟨sa,a⟩ := (fullSets_spec _ _ _).mp ha
    obtain ⟨sb,b⟩ := (fullSets_spec _ _ _).mp hb
    have ma : M.sub (meet M A B) A := fun x hx => ((mem_meet _ _ x).mp hx).1
    have sm : M.sub (meet M A B) Y := fun x hx => sa _ (ma _ hx)
    refine (fullSets_spec _ _ _).mpr ⟨sm,?_⟩
    rcases (binary_partition h ma sa).1.mp a with u|u
    · exact u
    have sc : M.sub (compl M A (meet M A B)) Y :=
      fun x hx => sa _ ((mem_compl _ _ x).mp hx).1
    have d : ∀ x, M.mem x B → ¬ M.mem x (compl M A (meet M A B)) := by
      intro x hx hc
      obtain ⟨v,w⟩ := (mem_compl _ _ _).mp hc
      exact w ((mem_meet _ _ _).mpr ⟨v,hx⟩)
    exact ((binary_split h sb sc d).2 ⟨b,u⟩).elim
  · intro A a
    rcases (binary_partition h a yy).1.mp h.1.one with u|u
    · exact .inl ((fullSets_spec _ _ _).mpr ⟨a,u⟩)
    · exact .inr ((fullSets_spec _ _ _).mpr
        ⟨fun x hx => ((mem_compl _ _ x).mp hx).1,u⟩)

theorem recover_law {Y κ : M.obj} (h : BinaryLaw M Y κ) :
    kappa M Y (fullSets M Y κ) = κ := by
  apply M.ext
  intro t
  rw [indicator_spec,h.1.graph]
  apply exists_congr
  intro A
  apply and_congr_right
  intro a
  have eq : ind M (fullSets M Y κ) A = read M κ A := by
    rcases h.2 A a with e|e
    · simp [ind,fullSets_spec,e,Ne.symm (one_ne_zero M)]
    · simp [ind,fullSets_spec,e,a]
  rw [eq]

theorem recover_ultra {Y W : M.obj} (h : Ultra M Y W) :
    fullSets M Y (kappa M Y W) = W := by
  apply M.ext
  intro A
  rw [fullSets_spec]
  constructor
  · exact fun e => (kappa_one W e.1).mp e.2
  · intro a
    have sub := (M.power_spec _ _).mp (h.typed _ a)
    exact ⟨sub,(kappa_one W sub).mpr a⟩
end IU851
