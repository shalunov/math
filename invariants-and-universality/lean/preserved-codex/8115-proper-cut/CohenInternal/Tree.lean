import CohenInternal.Fork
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

theorem cashD (e d : N M) (V G : Real M) (l j : N M)
    (b : RV C X) (k : Num C K₀) (p : Num C Q) (t : Num C T) :
    Num C (fun i => cash e d V (X i) G l (K₀ i) j (Q i) (T i)) := by
  apply stretchD _ (Num.cond (p.hi.eq (Num.const _)) p.lo ((Num.const l).add p.lo.s))
  apply countD (P:=fun i => slice (stake e d V (X i) G (K₀ i) j (Q i) (T i)) (T i))
  apply D.exR
  let z := RV.view (IU823FO.V.last C.up)
  exact ((Num.norm (IU823FO.V.last C)).up.eq (cylD z t.up.up)).and
    ((LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) b.up.up k.up.up t.up.up z).and
    ((p.up.up.hi.eq (Num.const _)).neg.imp
      (LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) (RV.const _) (Num.const _) t.up.up z)))

theorem portionD (e d : N M) (V G : Real M) (l j n h : N M)
    (b : RV C X) (k : Num C K₀) :
    Num C (fun i => size (portion e d V (X i) G l j n h (K₀ i)) h) := by
  apply countD (P:=fun i => slice (portion e d V (X i) G l j n h (K₀ i)) h)
  apply D.exR
  let z := RV.view (IU823FO.V.last C.up)
  exact ((Num.norm (IU823FO.V.last C)).up.eq (cylD z (Num.const _))).and
    ((crossedR _ _ _ _ _ _ _ _ z).and
      (LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) b.up.up k.up.up (Num.const _) z))

def priced (e d : N M) (V B G : Real M) (l j n h k : N M) :=
  paidAt e d V B G l k j (account e d V B G l j k) h
    (stretch (size (portion e d V B G l j n h k) h) n)

theorem pricedD (e d : N M) (V G : Real M) (l j n h : N M) (b : RV C X) (k : Num C K₀) :
    D C (fun i => priced e d V (X i) G l j n h (K₀ i)) := by
  apply D.exN
  let t := Num.norm (IU823FO.V.last C)
  exact (stretchD (stretchD (portionD _ _ _ _ _ _ _ _ b k).up (Num.const _)) t).le
    (stretchD (cashD _ _ _ _ _ _ b.up k.up (accountD _ _ _ _ _ _ b.up k.up) t) (Num.const _))

theorem priced.step (a : clear e d V B G l j n k)
    (u : ∀ y, Agree B y k → clear e d V y G l j n (S k) → priced e d V y G l j n h (S k)) :
    priced e d V B G l j n h k := by
  unfold priced
  apply paidAt.back
  rw [← account_succ]
  rcases total n (lo (account e d V B G l j (S k))) with r|r
  · exact paidAt.hit a r h
  obtain ⟨x,ax,z⟩ := Exit.bit_split B k 0 (.inl rfl)
  obtain ⟨y,ay,o⟩ := Exit.bit_split B k 1 (.inr rfl)
  have s := u _ ax (a.step r ax)
  have t := u _ ay (a.step r ay)
  unfold priced at s t
  rw [← account_agree _ _ _ _ _ _ ax] at s
  rw [← account_agree _ _ _ _ _ _ ay] at t
  rw [portion_split a r ax ay z o,stretch_add]
  exact paidAt.fork ax ay z o s t

theorem priced.tree (e d : N M) (V G : Real M) (l j n h q : N M) :
    ∀ k B, plus k q = h → clear e d V B G l j n k → priced e d V B G l j n h k := by
  apply D.ind (r:=fun q => ∀ k B, plus k q = h →
    clear e d V B G l j n k → priced e d V B G l j n h k) _ _ _ q
  · apply D.allN
    apply D.allR
    let i := (Num.norm (IU823FO.V.root M)).up.up
    let k := (Num.norm (IU823FO.V.last (base M))).up
    let b := RV.view (IU823FO.V.last (base M).up)
    exact ((k.add i).eq (Num.const _)).imp
      ((clearD _ _ _ _ _ _ _ b k).imp (pricedD _ _ _ _ _ _ _ _ b k))
  · intro k B eq a
    rw [p0] at eq
    subst k
    unfold priced paidAt
    rw [portion_zero a,zero_stretch]
    exact ⟨0,by rw [stretch_zero];exact zle _⟩
  intro i ih k B eq a
  rw [ps,← sp] at eq
  exact priced.step a (fun y _ b => ih _ y eq b)

theorem crossing_price (e d : N M) (V G : Real M) (l j n h : N M) :
    stretch (size (crossed e d V G l j n h) h) n ≤ pow h := by
  rcases casesN n with rfl|⟨n,rfl⟩
  · rw [stretch_zero];exact size_le (crossedR _ _ _ _ _ _ _ _) _
  let b := Listing.blank M
  have c : clear e d V b G l j (S n) 0 := by
    intro i hi
    rw [anti hi (zle _),account_zero,lo_cp]
    exact ltS.mpr (zle _)
  obtain ⟨t,a⟩ := priced.tree e d V G l j (S n) h h 0 b (by rw [comm,p0]) c
  have eq : portion e d V b G l j (S n) h 0 = crossed e d V G l j (S n) h := by
    funext z
    exact propext ⟨fun x => x.1,fun x => ⟨x,fun i hi => (lt0 i hi).elim⟩⟩
  rw [eq,account_zero,flat _ _ _ _ _ _ _ _ _ (hi_cp _ _),lo_cp,stretch_zero] at a
  apply cancel_stretch (n:=t)
  rw [scaled_pow]
  exact ll a (stretch_mono _ (size_le (trialR _ _ _ _ _) _))

end CohenInternal
