import LowCard1634
import M2Forcing1634

/-! The LMSW faces. A label sees exactly the subtuple in increasing
index order. The decoder constructed here is fixed already before M₂.
The target and the independent labels may all be new in M₂. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order Set IU1631 IU1632 EastonGround
universe u
variable {κ : Cardinal.{u}} {n : ℕ}

abbrev C (κ : Cardinal.{u}) := Color κ
abbrev R := PosetRO M2.{u}
abbrev Part (κ : Cardinal.{u}) := Index R (C κ)

def faces (n : ℕ) (κ : Cardinal.{u}) : System.{u} where
  decoder := PUnit.{u+1}
  label := ULift.{u} (Fin (n+1))
  site _ := Fin (n+1) → C κ
  domain _ := Fin n → C κ
  slot _ := ULift.{u} (Fin (n+1))
  used _ := inferInstance
  owner _ i := i
  project _ i x := i.down.removeNth x

def U (κ : Cardinal.{u}) (n : ℕ) : Prop :=
  ∃ F : (Fin (n+1) → C κ) → C κ, ∀ A : (Fin (n+1) → C κ) → Part κ,
    ∃ L : Fin (n+1) → (Fin n → C κ) → Part κ,
      ∀ (x z : Fin (n+1) → C κ) (p : R), (∀ i, p ≤ (L i (i.removeNth x)).piece (z i)) →
        p ≤ (A x).piece (F z)

theorem jointly {I X : Type u} (hI : #I ≤ ℵ₀) (f : I → Index R X) :
    ∃ a : Index R (I → X), ∀ v i, a.piece v ≤ (f i).piece (v i) := by
  let w (v : I → X) := ⨅ i, (f i).piece (v i)
  have hw : (⨆ v, w v) = ⊤ := by
    apply top_unique
    refine le_of_positive_dense fun p _ => ?_
    obtain ⟨q, hq, v, hv⟩ := ro_decide_short K1 m2Closed
      (hI.trans_lt (lt_succ _)) (fun i x => (f i).piece x) p
        (fun i => le_top.trans (f i).total.ge)
    exact ⟨q, hq, (condition_le_iff _ _).mp (le_iSup_of_le v (le_iInf hv))⟩
  refine ⟨⟨w, hw, ?_⟩, fun v i => iInf_le _ i⟩
  intro v z h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact ((f i).apart hi).mono (iInf_le _ i) (iInf_le _ i)

section
variable {I X B : Type u} [CompleteBooleanAlgebra B]

def pushPart (a : Index B I) (e : I → X) : Index B X where
  piece y := ⨆ x : {x // e x = y}, a.piece x.val
  total := top_unique <| a.total.ge.trans <| iSup_le fun x =>
    le_iSup_of_le (e x) (le_iSup_of_le ⟨x,rfl⟩ le_rfl)
  apart := by
    intro y z ne
    refine iSup_disjoint_iff.2 fun i => disjoint_iSup_iff.2 fun j => a.apart ?_
    exact fun h => ne (i.property.symm.trans ((congrArg e h).trans j.property))

theorem pushBelow (a : Index B I) (e : I → X) (i : I) :
    a.piece i ≤ (pushPart a e).piece (e i) :=
  le_iSup_of_le (⟨i,rfl⟩ : {j // e j = e i}) le_rfl

theorem pushBound (a : Index B I) (e : I → X) (x : X) {p : B}
    (h : ∀ i, e i = x → a.piece i ≤ p) : (pushPart a e).piece x ≤ p :=
  iSup_le fun i => h i i.property
end

def Slice (κ : Cardinal.{u}) (n : ℕ) : Prop :=
  ∃ F : C κ → (Fin (n+1) → C κ) → (Fin (n+1) → C κ) → C κ,
    ∀ (b : C κ) (A : (Fin (n+1) → C κ) → Part κ),
      ∃ L : Fin (n+1) → (Fin n → C κ) → Part κ,
        ∀ (x z : Fin (n+1) → C κ) (p : R), (∀ i, x i ≤ b) →
          (∀ i, p ≤ (L i (i.removeNth x)).piece (z i)) → p ≤ (A x).piece (F b x z)

def clip (b x : C κ) : Iic b := ⟨min x b, min_le_right x b⟩

theorem clip_val {b x : C κ} (h : x ≤ b) : (clip b x).val = x := min_eq_left h

theorem baseSlice (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1) : Slice K1.{u} 0 := by
  have : Nonempty (C K1.{u}) := colorNonempty inf1
  have card (b : C K1.{u}) : #(Iic b → C K1.{u}) ≤ K1.{u} := by
    rw [mk_arrow, lift_id, lift_id, mk_ord_toType]
    exact (power_le_power_left (aleph0_pos.trans_le inf1).ne' (smallSlice le_rfl b)).trans_eq
      (lowPowers hCH).1
  choose e d hd using fun b => splitCode (card b)
  refine ⟨fun b x z => d b (z 0) (clip b (x 0)), fun b A => ?_⟩
  obtain ⟨v,hv⟩ := jointly (smallSlice le_rfl b) (fun t => A (fun _ => t.val))
  refine ⟨fun _ _ => pushPart v (e b), fun x z p hx hz => (hz 0).trans ?_⟩
  refine pushBound v (e b) (z 0) (fun a ha => ?_)
  dsimp only
  rw [← ha, hd]
  have hh := hv a (clip b (x 0))
  rw [show (fun _ : Fin 1 => (clip b (x 0)).val) = x by
    funext i; rw [clip_val (hx 0), Subsingleton.elim i 0]] at hh
  exact hh

abbrev Slots (n : ℕ) : Type u := ULift.{u} (Fin (n+2) × Fin (n+1))
abbrev Pack (n : ℕ) (κ : Cardinal.{u}) := (Fin (n+2) → C κ) × (Slots n → C κ)

theorem packCard (n : ℕ) (hκ : ℵ₀ ≤ κ) : #(Pack n κ) ≤ κ := by
  rw [mk_prod, lift_id, lift_id]
  refine (mul_le_mul' (finitePower hκ (mk_ord_toType _).le) ?_).trans_eq (mul_eq_self hκ)
  rw [mk_arrow, lift_id, lift_id, mk_ord_toType, mk_fintype]
  exact power_nat_le hκ

def peak (x : Fin (n+2) → C κ) : Fin (n+2) :=
  (Finset.exists_max_image Finset.univ x Finset.univ_nonempty).choose

theorem le_peak (x : Fin (n+2) → C κ) (i) : x i ≤ x (peak x) :=
  (Finset.exists_max_image Finset.univ x Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ _)

def hole (i : Fin (n+2)) (d : C κ) (t : Fin (n+1) → C κ) : Fin (n+2) → C κ :=
  i.insertNth d t

theorem hole_eq (x : Fin (n+2) → C κ) (d : C κ) {i j : Fin (n+2)} (h : j ≠ i) :
    hole i d (i.removeNth x) j = x j := by
  rw [hole, Fin.insertNth_removeNth, Function.update_of_ne h]

theorem adjoin (hκ : ℵ₀ ≤ κ) (h : Slice κ n) : U κ (n+1) := by
  obtain ⟨F,hF⟩ := h
  have : Nonempty (C κ) := colorNonempty hκ
  obtain ⟨e,d,hd⟩ := splitCode (packCard n hκ)
  let read (z : Fin (n+2) → C κ) (j : Fin (n+2)) := (d (z (j.succAbove 0))).1 j
  let out (z : Fin (n+2) → C κ) (j : Fin (n+2)) (k : Fin (n+1)) :=
    (d (z (j.succAbove k))).2 ⟨j,k⟩
  refine ⟨fun z => let x := read z; let j := peak x; F (x j) (j.removeNth x) (out z j), ?_⟩
  intro A
  choose L hl using fun (j : Fin (n+2)) (b : C κ) => hF b (fun t => A (j.insertNth b t))
  let query (y : Fin (n+2) → C κ) (a : Slots.{u} n) :=
    L a.down.1 (y a.down.1) a.down.2 (a.down.2.removeNth (a.down.1.removeNth y))
  have hs : #(Slots.{u} n) ≤ ℵ₀ := by rw [mk_fintype]; exact natCast_lt_aleph0.le
  choose w hw using fun y => jointly hs (query y)
  let lab (y : Fin (n+2) → C κ) := pushPart (w y) (fun v => e (y,v))
  refine ⟨fun i t => lab (hole i (zeroColor hκ) t), fun x z p hz => ?_⟩
  by_cases hp : p = ⊥
  · exact hp.symm ▸ bot_le
  let y (i : Fin (n+2)) := hole i (zeroColor hκ) (i.removeNth x)
  have raw (i : Fin (n+2)) : (d (z i)).1 = y i := by
    by_contra hn
    apply hp
    refine bot_unique ((hz i).trans (pushBound _ _ _ ?_))
    intro v hv
    exact (hn (by rw [← hv, hd])).elim
  have rd : read z = x := by
    funext j
    unfold read
    rw [raw]
    exact hole_eq _ _ (Fin.succAbove_ne _ _).symm
  dsimp only
  rw [rd]
  let j := peak x
  have hh := hl j (x j) (j.removeNth x) (out z j) p (fun k => le_peak x (j.succAbove k))
  rw [Fin.insertNth_removeNth, Function.update_eq_self] at hh
  apply hh
  intro k
  let i := j.succAbove k
  have h1 : y i j = x j := hole_eq _ _ (Fin.succAbove_ne _ _).symm
  have h2 : k.removeNth (j.removeNth (y i)) = k.removeNth (j.removeNth x) := by
    funext l
    exact hole_eq _ _ (fun h => k.succAbove_ne l (Fin.succAbove_right_injective h))
  refine (hz i).trans (pushBound _ _ _ ?_)
  intro v hv
  change e (y i, v) = z (j.succAbove k) at hv
  unfold out
  rw [← hv, hd]
  have hv' := hw (y i) v ⟨j,k⟩
  dsimp only [query] at hv'
  rw [h1, h2] at hv'
  exact hv'

/-- All possible output colours on one slice are bounded simultaneously.
Each cell contributes at most ℵ₁ colours by the actual chain condition. -/
theorem boundValues {I : Type u} (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1)
    (hk : K1 ≤ κ) (hI : #I ≤ κ) (a : I → Part (succ κ)) :
    ∃ b, ∀ i t, (a i).piece t ≠ ⊥ → t ≤ b := by
  let D (i : I) := {x | (a i).piece x ≠ ⊥}
  have hs (i : I) : #(D i) < K2 := by
    let f (x : D i) := (a i).piece x.val
    have hinj : Function.Injective f := by
      intro x y e
      by_contra ne
      have h : Disjoint (f x) (f y) := (a i).apart (fun he => ne (Subtype.ext he))
      rw [e] at h
      exact y.property (disjoint_self.1 h)
    rw [← mk_range_eq f hinj]
    apply ro_cc (m2CC hCH)
    · rintro ⟨x,hx⟩
      exact x.property hx
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
      exact (a i).apart (fun e => h (congrArg f (Subtype.ext e)))
  have hu : #(⋃ i, D i) ≤ κ := le_of_lt_succ
    ((card_iUnion_lt_iff_forall_of_isRegular (isRegular_succ (inf1.trans hk))
      (hI.trans_lt (lt_succ _))).2 (fun i => (hs i).trans_le (succ_le_succ hk)))
  obtain ⟨b,hb⟩ := stageBound (inf1.trans hk) hu Subtype.val
  exact ⟨b,fun i t ht => (hb ⟨t,mem_iUnion.2 ⟨i,ht⟩⟩).le⟩

theorem compress_at (b : C (succ κ)) (a : Part (succ κ))
    (ha : ∀ t, a.piece t ≠ ⊥ → t ≤ b)
    (e : Iic b → C κ) (d : C κ → Iic b) (hd : ∀ x, d (e x) = x) (c : C κ) :
    (pushPart a (fun t => e (clip b t))).piece c ≤ a.piece (d c).val := by
  refine pushBound _ _ _ (fun t ht => ?_)
  by_cases h : a.piece t = ⊥
  · rw [h]; exact bot_le
  rw [← ht, hd, clip_val (ha t h)]

/-- A uniform upper bound on the output of each slice is sent with
each old label. It can be much larger than the greatest input. -/
theorem successorSlice (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1)
    (hk : K1 ≤ κ) (h : U κ n) : Slice (succ κ) n := by
  obtain ⟨F,hF⟩ := h
  have hκ := inf1.trans hk
  have hs := hκ.trans (le_succ _)
  have : Nonempty (C κ) := colorNonempty hκ
  have : Nonempty (C (succ κ)) := colorNonempty hs
  have hi (b : C (succ κ)) : Nonempty (Iic b) := ⟨⟨b, mem_Iic.mpr le_rfl⟩⟩
  choose e d hd using fun b => @splitCode κ (Iic b) (hi b) (smallSlice hκ b)
  have hpair : #(C (succ κ) × C κ) ≤ succ κ := by
    rw [mk_prod, lift_id, lift_id, mk_ord_toType, mk_ord_toType]
    exact (mul_le_mul' le_rfl (le_succ κ)).trans_eq (mul_eq_self hs)
  obtain ⟨tag,get,ht⟩ := splitCode hpair
  refine ⟨fun _ _ z => (d (get (z 0)).1 (F (fun i => (get (z i)).2))).val, fun b A => ?_⟩
  let pre (y : Fin (n+1) → C κ) := A (fun i => (d b (y i)).val)
  obtain ⟨β,hβ⟩ := boundValues hCH hk (finitePower hκ (mk_ord_toType κ).le) pre
  obtain ⟨L,hL⟩ := hF (fun y => pushPart (pre y) (fun t => e β (clip β t)))
  let map (x : C (succ κ)) := e b (clip b x)
  let lab (i : Fin (n+1)) (v : Fin n → C (succ κ)) :=
    pushPart (L i (fun j => map (v j))) (fun t => tag (β,t))
  refine ⟨lab,fun x z p hx hz => ?_⟩
  by_cases hp : p = ⊥
  · rw [hp]; exact bot_le
  have hzero : (get (z 0)).1 = β := by
    by_contra hn
    apply hp
    refine bot_unique ((hz 0).trans (pushBound _ _ _ ?_))
    intro t he
    exact (hn (by rw [← he, ht])).elim
  let y (i : Fin (n+1)) := map (x i)
  have hv := hL y (fun i => (get (z i)).2) p (fun i => (hz i).trans (pushBound _ _ _ (by
    intro t he
    rw [← he, ht]
    exact le_rfl)))
  have hc := hv.trans (compress_at β (pre y) (hβ y) (e β) (d β) (hd β) _)
  have heq : pre y = A x := by
    unfold pre
    congr 1
    funext i
    unfold y map
    rw [hd, clip_val (hx i)]
  rw [heq] at hc
  dsimp only
  rw [hzero]
  exact hc

theorem fourFaces (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1) :
    U K1.{u} 1 ∧ U K2.{u} 2 ∧ U K3.{u} 3 := by
  have u1 := adjoin inf1 (baseSlice hCH)
  have u2 := adjoin inf2 (successorSlice hCH le_rfl u1)
  exact ⟨u1,u2,adjoin inf3 (successorSlice hCH (le_succ _) u2)⟩

end IU1634
#print axioms IU1634.fourFaces
