import CohenInternal.Low
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenInternal
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}
variable {Q₀ : Real M → Prop}

def fiber (Q : Real M → Prop) (e : N M) (V B : Real M) (i h : N M) (z : Real M) :=
  Q z ∧ trial e V B i h z

theorem fiberR (r : Region M Q₀) (e : N M) (V B : Real M) (i h : N M) :
    Region M (fiber Q₀ e V B i h) := fun u => (r u).and (trialR _ _ _ _ _ u)

theorem fiberL (r : Local h Q₀) (e : N M) (V B : Real M) (i : N M) :
    Local h (fiber Q₀ e V B i h) := fun _ _ a g => ⟨r _ _ a g.1,trialL _ _ _ _ _ _ _ a g.2⟩

def invoice (Q : Real M → Prop) (e : N M) (V B : Real M) (l i h : N M) :=
  paidAt e 0 V B V 0 i 0 (cp 0 0) h (stretch (size (fiber Q e V B i h) h) l)

theorem invoiceD (r : Region M Q₀) (e : N M) (V : Real M) (l h : N M)
    (b : RV C X) (i : Num C I) : D C (fun t => invoice Q₀ e V (X t) l (I t) h) := by
  have u : Num C (fun t => size (fiber Q₀ e V (X t) (I t) h) h) := by
    apply countD (P:=fun t => slice (fiber Q₀ e V (X t) (I t) h) h)
    apply D.exR
    let z := RV.view (IU823FO.V.last C.up)
    exact ((Num.norm (IU823FO.V.last C)).up.eq (cylD z (Num.const _))).and
      ((r z).and (LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) b.up.up i.up.up
        (Num.const _) z))
  apply D.exN
  let t := Num.norm (IU823FO.V.last C)
  exact (stretchD (stretchD u.up (Num.const _)) t).le
    (stretchD (cashD _ _ _ _ _ _ b.up i.up (Num.const _) t) (Num.const _))

theorem invoice.trivial (q : ∀ z, ¬ fiber Q₀ e V B k h z) (l : N M) :
    invoice Q₀ e V B l k h := by
  have z : size (fiber Q₀ e V B k h) h = 0 :=
    (Card.zero (P:=slice (fiber Q₀ e V B k h) h) fun _ ⟨s,_,r⟩ => q s r).value
  unfold invoice
  rw [z,zero_stretch]
  exact ⟨0,by rw [stretch_zero];exact zle _⟩

theorem invoice.small (r : Region M Q₀) (g : small e d V B G l k j)
    (q : ∀ z, fiber Q₀ e V B k h z → trial d V G j h z) : invoice Q₀ e V B l k h := by
  have p := size_mono (fiberR r e V B k h) (bothR e d V B G k j h) h
    (fun z a => ⟨a.2,q z a⟩)
  obtain ⟨t,b⟩ := g h
  refine ⟨t,?_⟩
  rw [flat _ _ _ _ _ _ _ _ _ (hi_cp _ _),lo_cp,stretch_zero]
  exact ll (stretch_mono _ (stretch_mono _ p)) b

theorem invoice.step (r : Region M Q₀) (a : Local h Q₀)
    (u : ∀ z, Q₀ z → ∃ y, trial e V y k h z)
    (lt : i < k) (B : Real M) (w : ∀ y, invoice Q₀ e V y l (S i) h) :
    invoice Q₀ e V B l i h := by
  obtain ⟨x,ax,z⟩ := Exit.bit_split B i 0 (.inl rfl)
  obtain ⟨y,ay,o⟩ := Exit.bit_split B i 1 (.inr rfl)
  have eq : size (fiber Q₀ e V B i h) h =
      plus (size (fiber Q₀ e V x (S i) h) h) (size (fiber Q₀ e V y (S i) h) h) := by
    apply size_add (fiberR r _ _ _ _ _) (fiberR r _ _ _ _ _) (fiberL a _ _ _ _)
      (fun _ p q => trial_sep z o p.2 q.2)
    intro s
    constructor
    · rintro ⟨v,f⟩
      obtain ⟨t,g⟩ := u s v
      have bitw : bit t i = 0 ∨ bit t i = 1 := by unfold bit; split <;> simp
      rcases bitw with bw|bw
      · exact .inl ⟨v,trial_child ax f lt g (z.trans bw.symm)⟩
      exact .inr ⟨v,trial_child ay f lt g (o.trans bw.symm)⟩
    rintro (⟨v,f⟩|⟨v,f⟩)
    · exact ⟨v,trial_parent ax f⟩
    exact ⟨v,trial_parent ay f⟩
  unfold invoice
  rw [eq,stretch_add]
  exact paidAt.fork ax ay z o (w x) (w y)

theorem finite_cost (r : Region M Q₀) (a : Local h Q₀)
    (u : ∀ z, Q₀ z → ∃ y, trial e V y k h z)
    (g : ∀ B, invoice Q₀ e V B l k h) :
    stretch (size Q₀ h) l ≤ pow h := by
  have f (q : N M) : ∀ i, plus i q = k → ∀ B, invoice Q₀ e V B l i h := by
    apply D.ind (r:=fun q => ∀ i, plus i q = k → ∀ B, invoice Q₀ e V B l i h) _ _ _ q
    · apply D.allN
      let i := Num.norm (IU823FO.V.last (base M))
      apply D.imp ((i.add (Num.norm (IU823FO.V.root M)).up).eq (Num.const _))
      apply D.allR
      exact invoiceD r _ _ _ _ (RV.view (IU823FO.V.last _)) i.up
    · intro i eq
      rw [p0] at eq
      rwa [eq]
    intro t ih i eq B
    rw [ps,← sp] at eq
    have lt : i < k := by rw [← eq];exact tll (next _) (leP _ _)
    exact invoice.step r a u lt _ (ih _ eq)
  let b := Listing.blank M
  obtain ⟨t,c⟩ := f k 0 (by rw [comm,p0]) b
  have eq : fiber Q₀ e V b 0 h = Q₀ := by
    funext z
    exact propext ⟨fun x => x.1,fun x => ⟨x,fun i hi => (lt0 i hi).elim⟩⟩
  rw [eq,flat _ _ _ _ _ _ _ _ _ (hi_cp _ _),lo_cp,stretch_zero] at c
  apply cancel_stretch (n:=t)
  rw [scaled_pow]
  exact ll c (stretch_mono _ (size_le (trialR _ _ _ _ _) _))

/-- Any family of requests uniquely selected on length-k first prefixes.
No totality or uniformity of the selection is used. -/
def requests (e d : N M) (V : Real M) (A : Real M → N M → Prop)
    (l k h : N M) (z : Real M) :=
  ∃ B w, A B w ∧ small e d V B (sample w) l k (lo w) ∧
    both e d V B (sample w) k (lo w) h z

theorem requests_local (e d : N M) (V : Real M) (A : Real M → N M → Prop) (l k h : N M) :
    Local h (requests e d V A l k h) := by
  rintro s z v ⟨B,w,p,q,r⟩
  exact ⟨B,w,p,q,bothL _ _ _ _ _ _ _ _ _ _ v r⟩

theorem requests_price {A : Real M → N M → Prop} (r : Region M Q₀) (a : Local h Q₀)
    (u : ∀ z, Q₀ z → requests e d V A l k h z)
    (g : ∀ B C w v, Agree B C k → A B w → A C v → w = v) :
    stretch (size Q₀ h) l ≤ pow h := by
  apply finite_cost (k:=k) (e:=e) (V:=V) r a
  · intro z v
    obtain ⟨y,_,_,_,q⟩ := u _ v
    exact ⟨y,q.1⟩
  intro B
  by_cases f : ∃ z, fiber Q₀ e V B k h z
  · obtain ⟨z,r₁,r₂⟩ := f
    obtain ⟨b,w,v,q,p⟩ := u z r₁
    have bg : Agree b B k := fun i h => out_definite (p.1 _ h) (r₂ i h)
    apply invoice.small r (q.base bg)
    rintro s ⟨t₁,t₂⟩
    obtain ⟨c,m,h,_,wrote⟩ := u s t₁
    have bc : Agree b c k := fun i h => (bg i h).trans (out_definite (t₂ i h) (wrote.1 i h))
    rw [g _ _ _ _ bc v h]
    exact wrote.2
  exact invoice.trivial (fun z v => f ⟨z,v⟩) l

end CohenInternal
