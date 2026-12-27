import IU222TagBudgets
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {x C E : Real M} {n k a : N M} {f : Fn M}
variable {T : N M → Real M → N M}

def Domain (k : N M) (f : Fn M) (n : N M) (E r : Real M) :=
  label k f r < n ∧ Safe E (residual k r)

def observe (k : N M) (f : Fn M) (Y : N M → Real M → Real M) (r : Real M) :=
  Y (label k f r) (residual k r)

theorem domainD (h : Chart k f) (n : N M) (E : Real M) :
    Region M (Domain k f n E) := fun r =>
  ((labelD h r).lt (Num.const _)).and (clearD acts E (residualD k r))

theorem observeD (h : Chart k f) {Y : N M → Real M → Real M} (d : Signals M Y) :
    SignalD M (observe k f Y) :=
  fun r => d (labelD h r) (residualD k r)

theorem obs_domain (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) : UniformAE k f n (fun i r =>
      Domain k f n E (install (f i) r)) := by
  apply (uniform_iff ad h l (fun i r => domainD h n E
    (installD ((FnV.fixed h.1).call i) r))).mpr
  apply (safe_code ad o.small).1.imp
  intro r v i u
  unfold Domain
  rw [(chart_install h (tll u l) r).1,(chart_install h (tll u l) r).2]
  exact ⟨u,v⟩

def IsObserved (D : Real M → Prop) (X Y : Real M → Real M) :=
  ∀ r s, D r → D s → X r = X s → Y r = Y s → r = s

theorem recover_sample (h : Chart k f) {Y : N M → Real M → Real M}
    (v : ∀ r, Safe E r → ∀ i j, i < n → j < n → Y i r = Y j r → i = j) :
    IsObserved (Domain k f n E) (residual k) (observe k f Y) := by
  intro r s u z eq e
  unfold observe at e
  rw [eq] at e
  have t := v _ z.2 _ _ u.1 z.1 e
  exact (chart_round h r).symm.trans (by rw [eq,t,chart_round h])

structure ChangeData (D : Real M → Prop) (X Y Z : Real M → Real M) : Prop where
  domain : Region M D
  input : SignalD M X
  left : SignalD M Y
  right : SignalD M Z
  recover : IsObserved D X Y
  reverse : IsObserved D X Z
  link : ∀ r, D r → degree (Y r) = degree (Z r)

theorem tagged_change (o : Obstruction x n G C E) (h : Chart k f) (t : Indices M T)
    (a : N M) : ChangeData (Domain k f n E) (residual k) (observe k f (received G T))
      (observe k f (shifted G n a T)) where
  domain := domainD h n E
  input := residualD k
  left := observeD h (receivedD _ t)
  right := observeD h (shiftedD _ _ _ t)
  recover := recover_sample h (fun _ v _ _ u z => obs_recovers o v u z)
  reverse := recover_sample h (fun _ v _ _ u z => shifted_recovers o v u z)
  link := fun _ u => obs_equivalent o u.2 _ u.1 _

def bundle (Y : N M → Real M → Real M) (r : Real M) :=
  tape (fun j => bit (Y (lo j) r) (hi j))

theorem bundleD {Y : N M → Real M → Real M} (d : Signals M Y) :
    SignalD M (bundle Y) := by
  intro Γ A r v
  let i := Num.norm (V.last A)
  exact FnV.tape (bitD (d i.lo v.up) i.hi)

theorem bundle_at {Y : N M → Real M → Real M} (d : Signals M Y)
    (i : N M) (r : Real M) : stripe (bundle Y r) i = Y i r := by
  have v : Inside (fun j => bit (Y (lo j) r) (hi j)) := by
    let j := Num.norm (V.root M)
    exact graph_exists (bitD (d j.lo (RV.const _)) j.hi)
  apply Real.by_bit
  intro j
  rw [stripe_bit,bundle,v.bit_tape,lo_cp,hi_cp,bit_bool]

/-- A single graph on the original fair sample, including every internal
command. Selection is applied only to the graph of a total defined function. -/
theorem borel_bank (ad : AD M) {Y : N M → Real M → Real M} (d : Signals M Y) :
    ∃ H, ∃ B U : Real M, Borel H B ∧ Small U ∧ ∀ r, ¬AllOpen U r →
      ∀ i, stripe (value H r) i = Y i r := by
  let D₀ := fun b => ∃ z : Real M, b = M.ordered z.v (bundle Y z).v
  have t : D (base M) D₀ := by
    apply D.exR
    let z := RV.view (V.last (base M))
    exact (V.root M).up.eq (z.v.ord (bundleD d z).v)
  obtain ⟨R,v⟩ := sep (M.power (M.power (M.power M.omega))) t
  have u : Typed M R := by
    intro b h
    obtain ⟨z,l⟩ := ((v b).mp h).2
    exact ⟨z,_,l⟩
  have q : Total M R := fun z => ⟨bundle Y z,(v _).mpr
    ⟨pair_bound ((M.power_spec _ _).mpr z.sub) ((M.power_spec _ _).mpr (bundle Y z).sub),
      z,rfl⟩⟩
  obtain ⟨H,B,U,h,e,w⟩ := (printed_local_selection_821 M ad R u q).1
  refine ⟨H,B,U,h,e,fun r a i => ?_⟩
  obtain ⟨s,g⟩ := h.2.1 r
  obtain ⟨z,l⟩ := ((v _).mp (w r s a g)).2
  obtain ⟨y,b⟩ := op_inj (M:=M) l
  rw [value_eq h g,Real.ext b,Real.ext y,bundle_at d]

end IU222FO.Decode
