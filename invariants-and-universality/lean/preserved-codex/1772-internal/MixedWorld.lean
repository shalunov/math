import MixedPoint
/-! Two-valued realization of the graph quantifiers. No global join
completeness or ambient genericity is assumed of a truth filter. -/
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


variable {m : Mode r} {F : Family r J d}

theorem refine_cover {ι : Type (u+1)} (v : ι → B) (h : d ≤ ⨆ i, v i) :
    ∃ (I : Type u) (a : I → B) (k : I → ι),
      (∀ i j, i ≠ j → Disjoint (a i) (a j)) ∧ d ≤ ⨆ i, a i ∧ ∀ i, a i ≤ v (k i) := by
  let R (p : P) := condition p ≤ dᶜ ∨ ∃ i, condition p ≤ v i
  have dense : SparseNames.DenseBelow R := by
    intro p
    let g : Option ι → B := fun i => i.elim dᶜ v
    have sub : d ⊔ dᶜ ≤ ⨆ i, g i :=
      sup_le (h.trans (iSup_le fun i => le_iSup_of_le (some i) le_rfl))
        (le_iSup_of_le none le_rfl)
    obtain ⟨q,hq,i,hi⟩ := condition_choose (show condition p ≤ ⨆ i, g i from
      le_top.trans (sup_compl_eq_top.ge.trans sub))
    cases i with
    | none => exact ⟨q,hq,Or.inl hi⟩
    | some i => exact ⟨q,hq,Or.inr ⟨i,hi⟩⟩
  obtain ⟨C,hC,ht,ha,_⟩ := GlobalCover.partition R dense
  let I := {p : C // ∃ i, condition p.val ≤ v i}
  choose k hk using fun p : I => p.property
  refine ⟨I,fun p => condition p.val.val,k,fun i j ne =>
    ha _ _ (fun e => ne (Subtype.ext e)),?_,hk⟩
  rw [← top_inf_eq d,← ht,iSup_inf_eq]
  apply iSup_le
  intro p
  by_cases e : ∃ i, condition p.val ≤ v i
  · exact le_iSup_of_le (⟨p,e⟩ : I) inf_le_left
  · have hn := (hC p).resolve_right e
    exact ((inf_le_inf hn le_rfl).trans_eq (compl_inf_self _)).trans bot_le

structure Point (P : Type u) [Preorder P] where
  sees : PosetRO P → Prop
  top : sees ⊤
  proper : ¬sees ⊥
  up : ∀ {a b}, a ≤ b → sees a → sees b
  meet : ∀ {a b}, sees a → sees b → sees (a ⊓ b)

/-- An actual directed generic filter relative to a specified ground
collection of dense subsets, on the original forcing order. -/
structure Generic (P : Type u) [Preorder P] (ground : Set (Set P)) where
  G : Set P
  inhabited : G.Nonempty
  up : ∀ {p q}, p ≤ q → p ∈ G → q ∈ G
  directed : ∀ {p q}, p ∈ G → q ∈ G → ∃ t ∈ G, t ≤ p ∧ t ≤ q
  meets : ∀ D ∈ ground, SparseNames.DenseBelow (fun p => p ∈ D) → (G ∩ D).Nonempty

def Generic.point {ground : Set (Set P)} (g : Generic P ground) : Point P where
  sees b := ∃ p ∈ g.G, condition p ≤ b
  top := ⟨g.inhabited.choose,g.inhabited.choose_spec,le_top⟩
  proper := by
    rintro ⟨p,_,h⟩
    exact roSet_bot p ((condition_le_iff _ _).mp h)
  up := by
    rintro _ _ le ⟨p,hp,h⟩
    exact ⟨p,hp,h.trans le⟩
  meet := by
    rintro _ _ ⟨p,hp,h⟩ ⟨q,hq,k⟩
    obtain ⟨t,ht,h1,h2⟩ := g.directed hp hq
    exact ⟨t,ht,le_inf ((condition_mono h1).trans h) ((condition_mono h2).trans k)⟩

variable {W : Point P}

/-- The internal family is present and well-typed. Every guest present
here has an actual named index in its domain and a named embedding. -/
def Realizes (W : Point P) (m : Mode r) (F : Family r J d) : Prop :=
  W.sees d ∧ (∀ i, m.accepts true (F.values i).mat (F.idx.live i)) ∧
  ∀ u : Patch P m, W.sees u.extent →
    ∃ z E : N, W.sees (mem z F.domain) ∧ W.sees (u.result F z E)

theorem Receives.realizes (h : Receives m F) (hw : W.sees d) : Realizes W m F := by
  refine ⟨hw,h.1,?_⟩
  intro u hu
  obtain ⟨z,E,he⟩ := u.maximal h
  have ok := W.up he (W.meet hw hu)
  exact ⟨z,E,W.up (u.result_mem z E) ok,ok⟩

structure Test (P : Type u) [Preorder P] (m : Mode r) where
  X : Graph P r
  c : PosetRO P
  valid : Guest m X c

def fails (m : Mode r) (F : Family r J d) (x : Test P m) : B :=
  x.c ⊓ (available m F x.X)ᶜ

/-- Mix the obstructions themselves. If their join covered d, a
single mixed guest would refute the pointwise existential assertion. -/
theorem Realizes.local_cover (h : Realizes W m F) :
    ∃ b : B, b ≠ ⊥ ∧ HasFamily m J b := by
  let s := ⨆ x, fails m F x
  have hn : ¬ d ≤ s := by
    intro e
    obtain ⟨I,a,k,ha,hs,hk⟩ := refine_cover (fails m F) e
    let u : Patch P m := ⟨I,a,ha,fun i => (k i).c,fun i => (hk i).trans inf_le_left,
      fun i => (k i).X,fun i => (k i).valid⟩
    obtain ⟨z,E,_,hz⟩ := h.2.2 u (W.up hs h.1)
    apply W.proper
    refine W.up ?_ hz
    unfold Patch.result
    refine iSup_le fun i => ?_
    exact (inf_le_inf ((hk i).trans inf_le_right) (answers_le z E)).trans_eq (compl_inf_self _)
  let b := d ⊓ sᶜ
  obtain ⟨lab,hl⟩ := can_label J
  refine ⟨b,area_ne hn,internalize lab hl
    ⟨fun i => (F.values i).mat,fun i => m.host_change (h.2.1 i) b,?_⟩⟩
  intro G a hg p pb pa
  let x : Test P m := ⟨full G,a,le_top,hg,fun _ _ => le_top⟩
  have e : condition p ≤ available m F (full G) := by
    by_contra bad
    apply area_ne bad
    have hle : condition p ⊓ (available m F (full G))ᶜ ≤ s :=
      le_iSup_of_le x (inf_le_inf pa le_rfl)
    exact bot_unique ((le_inf hle (inf_le_left.trans (pb.trans inf_le_right))).trans_eq
      inf_compl_eq_bot)
  obtain ⟨q,hq,w,hw⟩ := condition_choose (D := fun w : Application m F (full G) => w.a) e
  have map : Embeds m w.a (full G) (F.values w.i) := ⟨w.E,w.valid⟩
  exact ⟨q,hq,w.i,(map.cut hw).fullSource (fun _ => le_top)⟩

def Realized (W : Point P) (m : Mode r) (t : Cardinal.{u}) : Prop :=
  (∃ (J : Type u) (F : Family r J (⊤ : B)), #J = t ∧ (∀ j, ⊤ ≤ F.idx.live j) ∧
    Realizes W m F) ∧
  ∀ (J : Type u) (a : B) (F : Family r J a), Realizes W m F → t ≤ #J

def Result (P : Type u) [Preorder P] (m : Mode r) (t : Cardinal.{u}) : Prop :=
  (∀ a : PosetRO P, a ≠ ⊥ → Exact m a t) ∧
    (∀ W : Point P, Realized W m t) ∧
    ∀ (ground : Set (Set P)) (g : Generic P ground), Realized g.point m t

theorem result_of_exact {t : Cardinal.{u}} (h : ∀ a : B, a ≠ ⊥ → Exact m a t) :
    Result P m t := by
  have all (W : Point P) : Realized W m t := by
    obtain ⟨J,F,card,live,hF⟩ := (h ⊤ (fun e => W.proper (e ▸ W.top))).2.1
    refine ⟨⟨J,F,card,live,hF.realizes W.top⟩,?_⟩
    intro K a H valid
    obtain ⟨b,hb,U,T,hT⟩ := valid.local_cover
    exact (h b hb).2.2 K U T hT
  exact ⟨h,all,fun _ g => all g.point⟩
end MixedBV.Internal
end
