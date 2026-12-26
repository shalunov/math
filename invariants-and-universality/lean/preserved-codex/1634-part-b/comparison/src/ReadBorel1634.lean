import SupportBorel1634
import CodesBorel1634

/-! Boolean well-founded induction computes a Borel test on any complete
restriction containing its code and its two inputs. This avoids assuming
that a name for a Borel code has a ground well-founded shape. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal IU1631 IU1637Cohen EastonGround Set Order
universe u
variable {κ : Cardinal.{u}} {S : Set (Coord κ)} {a b p : RO κ}

/-- Largest part on which the given bit is read in the retained subforcing. -/
def known (S : Set (Coord κ)) (a : RO κ) : RO κ :=
  ⨆ q : {q : RO κ // Supported S q ∧ Supported S (q ⊓ a)}, q.val

theorem known_support (S : Set (Coord κ)) (a : RO κ) : Supported S (known S a) :=
  Supported.iSup le_rfl (fun q => q.property.1)

theorem known_read (S : Set (Coord κ)) (a : RO κ) : Supported S (known S a ⊓ a) := by
  unfold known
  rw [iSup_inf_eq]
  exact Supported.iSup le_rfl (fun q => q.property.2)

theorem known_of (hp : Supported S p) (ha : Supported S (p ⊓ a)) : p ≤ known S a :=
  le_iSup (fun q : {q : RO κ // Supported S q ∧ Supported S (q ⊓ a)} => q.val) ⟨p,hp,ha⟩

theorem read_of_known (hp : Supported S p) (h : p ≤ known S a) : Supported S (p ⊓ a) := by
  have ht := hp.inf (known_read S a)
  rwa [← inf_assoc, inf_of_le_left h] at ht

theorem read_not_of_known (hp : Supported S p) (h : p ≤ known S a) :
    Supported S (p ⊓ aᶜ) := by
  have ht := hp.inf (Supported.compl le_rfl (read_of_known hp h))
  rwa [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq] at ht

structure Kept (S : Set (Coord κ)) (c : Code (RO κ)) : Prop where
  left : ∀ i j, Supported S (c.left i j)
  right : ∀ i j, Supported S (c.right i j)
  pos : ∀ i j, Supported S (c.pos i j)
  neg : ∀ i j, Supported S (c.neg i j)

theorem Kept.mono {c : Code (RO κ)} {S' : Set (Coord κ)}
    (h : Kept S c) (hS : S ⊆ S') : Kept S' c :=
  ⟨fun i j => (h.left i j).mono hS,fun i j => (h.right i j).mono hS,
    fun i j => (h.pos i j).mono hS,fun i j => (h.neg i j).mono hS⟩

theorem support_code (c : Code (RO κ)) : ∃ S : Set (Coord κ), S.Countable ∧ Kept S c := by
  let m (b : Bool × Bool) :=
    if b.1 then (if b.2 then c.left else c.right) else (if b.2 then c.pos else c.neg)
  obtain ⟨S,hS,h⟩ := support_family (fun z : (Bool × Bool) × ℕ × ℕ => m z.1 z.2.1 z.2.2)
  exact ⟨S,hS,fun i j => h ((true,true),i,j),fun i j => h ((true,false),i,j),
    fun i j => h ((false,true),i,j),fun i j => h ((false,false),i,j)⟩

/-- The antecedent demands knowledge of a child only where its edge is live. -/
theorem step_known {c : Code (RO κ)} {x y v : RealName (RO κ)}
    (hc : Kept S c) (hx : ∀ n, Supported S (x n)) (hy : ∀ n, Supported S (y n))
    (hp : Supported S p) (heq : ∀ i, p ≤ same (v i) (c.step x y v i))
    (i : ℕ) : p ≤ (⨅ j, c.edge i j ⇨ known S (v j)) ⇨ known S (v i) := by
  apply le_himp_iff.mpr
  let r := p ⊓ ⨅ j, c.edge i j ⇨ known S (v j)
  have hr : Supported S r := hp.inf (support_infimum fun j =>
    support_implies (support_sup (hc.pos i j) (hc.neg i j)) (known_support _ _))
  have hk (j : ℕ) : r ⊓ c.edge i j ≤ known S (v j) :=
    le_himp_iff.mp (inf_le_right.trans (iInf_le _ j))
  apply known_of hr
  rw [local_same ((show r ≤ p from inf_le_left).trans (heq i))]
  unfold Code.step
  rw [inf_sup_left,inf_iSup_eq _ (fun j => (c.pos i j ⊓ v j) ⊔ (c.neg i j ⊓ (v j)ᶜ))]
  apply support_sup
  · exact hr.inf (support_sup
      (Supported.iSup le_rfl (fun n => (hc.left i n).inf (hx n)))
      (Supported.iSup le_rfl (fun n => (hc.right i n).inf (hy n))))
  · apply Supported.iSup le_rfl
    intro j
    rw [inf_sup_left,← inf_assoc,← inf_assoc]
    exact support_sup
      (read_of_known (hr.inf (hc.pos i j)) ((inf_le_inf_left r le_sup_left).trans (hk j)))
      (read_not_of_known (hr.inf (hc.neg i j)) ((inf_le_inf_left r le_sup_right).trans (hk j)))

theorem code_read {c : Code (RO κ)} {x y : RealName (RO κ)}
    {v : Values (RO κ)} {T : Test (RO κ)}
    (hc : Kept S c) (hx : ∀ n, Supported S (x n)) (hy : ∀ n, Supported S (y n))
    (hp : Supported S p) (h : p ≤ c.reads v T) : Supported S (p ⊓ T x y) := by
  have he := (((h.trans inf_le_right).trans (iInf_le _ x)).trans (iInf_le _ y))
  have hw := (h.trans inf_le_left).trans (iInf_le _ (fun i => known S (v x y i)))
  have step := step_known hc hx hy hp (v := v x y)
    (fun i => (he.trans inf_le_right).trans (iInf_le _ i))
  have hk := (le_inf le_rfl (le_iInf step)).trans (le_himp_iff.mp hw)
  rw [← local_same (he.trans inf_le_left)]
  exact read_of_known hp (hk.trans (iInf_le _ 0))

end IU1634.Borel
