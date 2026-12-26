import IU311Borel
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

variable {d e x y : M.obj}
theorem near_all (hx : M.mem x (Cantor M)) (hy : M.mem y (Cantor M))
    (h : ∀ m : N M, Near M m x y) : x = y := by
  apply M.ext
  intro a
  by_cases ha : M.mem a M.omega
  · let i : N M := ⟨a,ha⟩
    exact h (S i) i (next _)
  exact ⟨fun u => (ha ((M.power_spec _ _).mp hx _ u)).elim,
    fun u => (ha ((M.power_spec _ _).mp hy _ u)).elim⟩

theorem isolate (hd : Win M d) (hx : M.mem x (Cantor M)) (h : ¬ M.mem x d) :
    ∃ m : N M, ∀ y, M.mem y d → ¬ Near M m x y := by
  apply hd.1.induct (P:=fun a => ∃ m : N M, ∀ y, M.mem y a → ¬ Near M m x y)
  · unfold Near
    obj311
  · exact ⟨0,fun _ e => (M.empty_spec _ e).elim⟩
  rintro t _ ⟨m,ih⟩ y hy _
  have ex : ∃ n : N M, ¬ Near M n x y := by
    apply Classical.byContradiction
    intro no
    have eq := near_all hx (hd.2 _ hy) fun n => Classical.byContradiction fun k => no ⟨n,k⟩
    exact h (eq.symm ▸ hy)
  obtain ⟨n,hn⟩ := ex
  obtain ⟨l,hl,hl'⟩ : ∃ l, m ≤ l ∧ n ≤ l := by
    rcases split_lt m n with h|h
    · exact ⟨_,le_of_lt h,refl _⟩
    · exact ⟨_,refl _,h⟩
  refine ⟨l,fun z hz hc => ?_⟩
  rcases (adjoin_iff _ _ _).mp hz with h'|rfl
  · exact ih z h' fun i hi => hc _ (tll hi hl)
  · exact hn fun i hi => hc _ (tll hi hl')

def Branch (M : Model.{u}) (d : M.obj) (l w : N M) :=
  ∃ r, M.mem r d ∧ ∀ i : N M, i < l → (M.mem i.v r ↔ look w i ≠ 0)
def enc (M : Model.{u}) (d : M.obj) (k : N M) :=
  cut M M.omega fun a =>
    (lo (asN M a) = 0 ∧ hi (asN M a) = k) ∨
    (lo (asN M a) ≠ 0 ∧ Branch M d (pred (lo (asN M a))) (hi (asN M a)))

theorem vEnc {Γ : Type u} {A : Ctx M Γ} {a : Γ → M.obj} {k : Γ → N M}
    (h : V A a) (hk : Num A k) : V A (fun t => enc M (a t) (k t)) := by
  unfold enc Branch
  apply vCut (V.const _)
  fw
theorem mem_enc (d : M.obj) (k i : N M) :
    M.mem i.v (enc M d k) ↔
      (lo i = 0 ∧ hi i = k) ∨ (lo i ≠ 0 ∧ Branch M d (pred (lo i)) (hi i)) := by
  unfold enc Branch
  rw [mem_cut _ (by fw),and_iff_right i.ok,asN_v]

theorem enc_real (d : M.obj) (k : N M) : M.mem (enc M d k) (Cantor M) := by
  apply (M.power_spec _ _).mpr
  intro a ha
  unfold enc Branch at ha
  rw [mem_cut _ (by fw)] at ha
  exact ha.1

theorem branch_enc (d : M.obj) (k l : N M) (r : Real M) :
    M.mem (cp (S l) (IU823FO.tab l (bit r))).v (enc M d k) ↔
      ∃ y, M.mem y d ∧ Near M l r.v y := by
  rw [mem_enc,lo_cp,hi_cp,pred_s,iff_false_intro (sn l),false_and,false_or,
    and_iff_right (sn l)]
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  unfold Near
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [look_tab (bitIn r) hi]
  unfold bit
  by_cases h : M.mem i.v r.v <;> simp [h,nz]

theorem enc_sub (hd : Win M d) (he : Win M e) {k j : N M}
    (eq : enc M d k = enc M e j) : M.sub d e := by
  intro r hr
  obtain ⟨r,rfl⟩ := (real_iff _ _).mp (hd.2 _ hr)
  apply Classical.byContradiction
  intro h
  obtain ⟨m,hm⟩ := isolate he (hd.2 _ hr) h
  have b := (branch_enc _ k m r).mpr ⟨_,hr,fun _ _ => Iff.rfl⟩
  rw [eq,branch_enc] at b
  obtain ⟨y,hy,h'⟩ := b
  exact hm _ hy h'

theorem enc_inj (hd : Win M d) (he : Win M e) {k j : N M}
    (eq : enc M d k = enc M e j) : d = e ∧ k = j := by
  refine ⟨M.ext _ _ (fun a => ⟨enc_sub hd he eq a,enc_sub he hd eq.symm a⟩),?_⟩
  have h := (mem_enc d k (cp 0 k)).mpr (.inl ⟨lo_cp _ _,hi_cp _ _⟩)
  rw [eq,mem_enc,lo_cp,hi_cp] at h
  exact h.elim And.right fun hn => (hn.1 rfl).elim


theorem near_enc (d : M.obj) (k n : N M) :
    ∃ m, ∀ e, Covers M m d e → Covers M m e d → Near M n (enc M d k) (enc M e k) := by
  have bound (l : N M) : ∃ m, ∀ i : N M, i < l → pred (lo i) < m := by
    apply D.ind (r:=fun l => ∃ m, ∀ i : N M, i < l → pred (lo i) < m)
      _ ⟨0,fun i h => (lt0 i h).elim⟩ _ l
    · fw
    rintro i ⟨m,h⟩
    rcases split_lt (pred (lo i)) m with a|a
    · refine ⟨m,fun j hj => ?_⟩
      rcases ltS.mp hj with rfl|b
      · exact a
      · exact h j b
    · refine ⟨S (pred (lo i)),fun j hj => ?_⟩
      rcases ltS.mp hj with rfl|b
      · exact next _
      · exact trans (h j b) (llt a (next _))
  obtain ⟨m,hm⟩ := bound n
  refine ⟨m,fun e he hd i small => ?_⟩
  rw [mem_enc,mem_enc]
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  have dir (a b) (h : Covers M m a b) :
      Branch M a (pred (lo i)) (hi i) → Branch M b (pred (lo i)) (hi i) := by
    rintro ⟨x,hx,h'⟩
    obtain ⟨y,hy,hc⟩ := h _ hx
    exact ⟨y,hy,fun j hj => (hc _ (trans hj (hm i small))).symm.trans (h' j hj)⟩
  exact ⟨dir _ _ he,dir _ _ hd⟩

/-- Parameter graphs indexed by the internal omega. The extra Cantor
embedding K is separate, so it can later be paired with any array. -/
structure Raw (M : Model.{u}) (P K : M.obj) : Prop where
  graph : On M M.omega P
  extra : EmbedsCantor M K
  runs : ∀ i : N M, EmbedsCantor M (read M P i.v)
  apart : ∀ i j : N M, ∀ x y, M.mem x (Cantor M) → M.mem y (Cantor M) →
    read M (read M P i.v) x = read M (read M P j.v) y → i = j
  disjoint : ∀ i : N M, ∀ x y, M.mem x (Cantor M) → M.mem y (Cantor M) →
    read M (read M P i.v) x ≠ read M K y
  dense : ∀ x, M.mem x (Cantor M) → ∀ n l : N M, ∃ j, l ≤ j ∧
    ∀ y, M.mem y (Cantor M) → Near M n x (read M (read M P j.v) y)

def valueAt (M : Model.{u}) (P z : M.obj) :=
  pick M.empty fun r => ∃ d, Win M d ∧ ∃ k j,
    token M d k j = z ∧ read M (read M P j.v) (enc M d k) = r

def rawBank (M : Model.{u}) (P : M.obj) := tab M (Tokens M) (valueAt M P)

theorem rawBank_spec (P : M.obj) :
    On M (Tokens M) (rawBank M P) ∧ ∀ d, Win M d → ∀ k j,
    point M (rawBank M P) d k j = read M (read M P j.v) (enc M d k) := by
  have hv := tab_spec (Tokens M) (f:=valueAt M P) (by
    unfold valueAt token Win
    apply V.pick (V.const _)
    repeat' first | with_reducible apply vEnc | step311)
  refine ⟨hv.1,fun D hD k j => ?_⟩
  rw [point,rawBank,hv.2 _ (in_tokens hD k j)]
  unfold valueAt
  apply pick_spec ⟨D,hD,k,j,rfl,rfl⟩
  rintro r ⟨A,_,l,i,eq,rfl⟩
  obtain ⟨rfl,h⟩ := op_inj eq
  obtain rfl := N.ext (op_inj h).1
  obtain rfl := N.ext (op_inj h).2
  rfl

variable {P K : M.obj}

theorem rawSupply (hp : Raw M P K) : Bank M (rawBank M P) ∧ PoolContinuous M (rawBank M P) := by
  obtain ⟨hg,he⟩ := rawBank_spec P
  have rep (z) (hz : M.mem z (Tokens M)) : ∃ d, Win M d ∧ ∃ i j, token M d i j = z := by
    unfold Tokens Win token at hz
    rw [mem_cut _ (by obj311)] at hz
    exact hz.2
  refine ⟨⟨hg,?_,?_,?_⟩,?_⟩
  · intro a b ha hb e
    obtain ⟨D,hD,k,j,rfl⟩ := rep _ ha
    obtain ⟨A,hA,l,i,rfl⟩ := rep _ hb
    change point M (rawBank M P) D k j = point M (rawBank M P) A l i at e
    rw [he _ hD,he _ hA] at e
    obtain rfl := hp.apart j i _ _ (enc_real _ _) (enc_real _ _) e
    obtain ⟨rfl,rfl⟩ := enc_inj hD hA ((hp.runs j).2.1 _ _ (enc_real _ _) (enc_real _ _) e)
    rfl
  · intro D hD k j
    rw [he _ hD]
    exact (hp.runs j).2.2.1 _ (enc_real _ _)
  · intro D hD k x hx n l
    obtain ⟨j,hj,h⟩ := hp.dense x hx n l
    exact ⟨j,hj,by rw [he _ hD]; exact h _ (enc_real _ _)⟩
  · intro D hD k j n
    obtain ⟨l,hl⟩ := (hp.runs j).2.2.2 _ (enc_real D k) n
    obtain ⟨m,hm⟩ := near_enc D k l
    refine ⟨m,fun A hA h₁ h₂ => ?_⟩
    rw [he _ hD,he _ hA]
    exact hl _ (enc_real _ _) (hm _ h₁ h₂)

theorem from_raw (hp : Raw M P K) : Copy M (build M (rawBank M P)) (lift M (rawBank M P)) :=
  geometric_copy (rawSupply hp).1 (rawSupply hp).2

end IU311Internal
