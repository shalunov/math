import IU1772Hosted
/-! The scale is a function in the membership structure. Limit spacing uses an internal initial upper bound whose successor still lies below the next site. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)

variable {N : ZFSet.{u}} {A : Type (u+1)} {c : Env N A} (U : Space N)

def Limit (i : ZFSet.{u}) : Prop :=
  (Nonvoid i ∧ (∀ j ∈ i, (∃ s ∈ i, j ∈ s)))

include U in
def Test.Limit {i : A → ZFSet.{u}}
    (hi : Slot c i) :
    Test c (fun w => Limit (i w)) :=
  (Test.and (Test.Nonvoid U hi) (Test.every U hi (Test.someIn U hi.up (Test.mem Slot.new.up Slot.new))))

def Gapped (N D L V : ZFSet.{u}) : Prop :=
  (∀ i ∈ D, (∀ r ∈ L, (pair i r ∈ V → ((∀ j ∈ i, (∀ t ∈ L, (pair j t ∈ V → (∃ s ∈ r, (∃ e ∈ r, (Next N t s ∧
    Next N s e)))))) ∧ (Limit i → (∃ b ∈ r, (∃ c ∈ r, (Initial N b ∧ (Next N b c ∧ (∀ j ∈ i, (∀ t ∈ L, (pair
    j t ∈ V → (∃ s ∈ r, (∃ e ∈ r, (Next N t s ∧ (Next N s e ∧ (e = b ∨ e ∈ b)))))))))))))))))

include U in
def Test.Gapped {D L V : A → ZFSet.{u}}
    (hD : Slot c D) (hL : Slot c L) (hV : Slot c V) :
    Test c (fun w => Gapped N (D w) (L w) (V w)) :=
  (Test.every U hD (Test.every U hL.up (Test.imp (Test.edge U Slot.new.up Slot.new hV.up.up) (Test.and
    (Test.every U Slot.new.up (Test.every U hL.up.up.up (Test.imp (Test.edge U Slot.new.up Slot.new
    hV.up.up.up.up) (Test.someIn U Slot.new.up.up (Test.someIn U Slot.new.up.up.up (Test.and (Test.next U
    Slot.new.up.up Slot.new.up) (Test.next U Slot.new.up Slot.new))))))) (Test.imp (Test.Limit U
    Slot.new.up) (Test.someIn U Slot.new (Test.someIn U Slot.new.up (Test.and (Test.initial U Slot.new.up)
    (Test.and (Test.next U Slot.new.up Slot.new) (Test.every U Slot.new.up.up.up (Test.every U
    hL.up.up.up.up.up (Test.imp (Test.edge U Slot.new.up Slot.new hV.up.up.up.up.up.up) (Test.someIn U
    Slot.new.up.up.up.up (Test.someIn U Slot.new.up.up.up.up.up (Test.and (Test.next U Slot.new.up.up
    Slot.new.up) (Test.and (Test.next U Slot.new.up Slot.new) (Test.or (Test.eq Slot.new
    Slot.new.up.up.up.up.up) (Test.mem Slot.new Slot.new.up.up.up.up.up))))))))))))))))))

def Scale (N D L V : ZFSet.{u}) : Prop :=
  (RegularRow N D L V ∧ Gapped N D L V)

include U in
def Test.Scale {D L V : A → ZFSet.{u}}
    (hD : Slot c D) (hL : Slot c L) (hV : Slot c V) :
    Test c (fun w => Scale N (D w) (L w) (V w)) :=
  (Test.and (Test.row U hD hL hV) (Test.Gapped U hD hL hV))

def Infinite (N r : ZFSet.{u}) : Prop :=
  (Initial N r ∧ (¬ FiniteOrdinal r))

include U in
def Test.Infinite {r : A → ZFSet.{u}}
    (hr : Slot c r) :
    Test c (fun w => Infinite N (r w)) :=
  (Test.and (Test.initial U hr) (Test.not (Test.FiniteOrdinal U hr)))

def Singular (N r : ZFSet.{u}) : Prop :=
  (Infinite N r ∧ (∃ d ∈ r, Cof N r d))

include U in
def Test.Singular {r : A → ZFSet.{u}}
    (hr : Slot c r) :
    Test c (fun w => Singular N (r w)) :=
  (Test.and (Test.Infinite U hr) (Test.someIn U hr (Test.cofinality U hr.up Slot.new)))

def PowerSize (N r t : ZFSet.{u}) : Prop :=
  (∃ B ∈ N, ((∀ z ∈ N, (z ∈ B ↔ Sub z r)) ∧ EqualSize N B t))

include U in
def Test.PowerSize {r t : A → ZFSet.{u}}
    (hr : Slot c r) (ht : Slot c t) :
    Test c (fun w => PowerSize N (r w) (t w)) :=
  (Test.ex (Test.and (Test.all (Test.iff (Test.mem Slot.new Slot.new.up) (Test.Sub U Slot.new hr.up.up)))
    (Test.EqualSize U Slot.new ht.up)))

def GCHAt (N r : ZFSet.{u}) : Prop :=
  (∃ s ∈ N, (Next N r s ∧ PowerSize N r s))

include U in
def Test.GCHAt {r : A → ZFSet.{u}}
    (hr : Slot c r) :
    Test c (fun w => GCHAt N (r w)) :=
  (Test.ex (Test.and (Test.next U hr.up Slot.new) (Test.PowerSize U hr.up Slot.new)))

def StrongLimit (N r : ZFSet.{u}) : Prop :=
  (∀ a ∈ r, (Initial N a → (∃ s ∈ r, (Initial N s ∧ PowerSize N a s))))

include U in
def Test.StrongLimit {r : A → ZFSet.{u}}
    (hr : Slot c r) :
    Test c (fun w => StrongLimit N (r w)) :=
  (Test.every U hr (Test.imp (Test.initial U Slot.new) (Test.someIn U hr.up (Test.and (Test.initial U
    Slot.new) (Test.PowerSize U Slot.new.up Slot.new)))))

/-- The infinite initial ordinals below r have order type r. -/
def Fixed (N r : ZFSet.{u}) : Prop :=
  (∃ f ∈ N, (Injects r r f ∧ ((∀ t ∈ r, (Infinite N t ↔ (∃ i ∈ r, pair i t ∈ f))) ∧ (∀ i ∈ r, (∀ j ∈ r, (∀ s
    ∈ r, (∀ t ∈ r, (pair i s ∈ f → (pair j t ∈ f → (i ∈ j ↔ s ∈ t))))))))))

include U in
def Test.Fixed {r : A → ZFSet.{u}}
    (hr : Slot c r) :
    Test c (fun w => Fixed N (r w)) :=
  (Test.ex (Test.and (Test.inj U hr.up hr.up Slot.new) (Test.and (Test.every U hr.up (Test.iff
    (Test.Infinite U Slot.new) (Test.someIn U hr.up.up (Test.edge U Slot.new Slot.new.up Slot.new.up.up))))
    (Test.every U hr.up (Test.every U hr.up.up (Test.every U hr.up.up.up (Test.every U hr.up.up.up.up
    (Test.imp (Test.edge U Slot.new.up.up.up Slot.new.up Slot.new.up.up.up.up) (Test.imp (Test.edge U
    Slot.new.up.up Slot.new Slot.new.up.up.up.up) (Test.iff (Test.mem Slot.new.up.up.up Slot.new.up.up)
    (Test.mem Slot.new.up Slot.new)))))))))))

def One (o : ZFSet.{u}) : Prop :=
  (∃ e ∈ o, (EmptySet e ∧ Step e o))

include U in
def Test.One {o : A → ZFSet.{u}}
    (ho : Slot c o) :
    Test c (fun w => One (o w)) :=
  (Test.someIn U ho (Test.and (Test.EmptySet U Slot.new) (Test.Step U Slot.new ho.up)))

def CofSelected (J r : ZFSet.{u}) : Prop :=
  (∀ x ∈ r, (∃ y ∈ r, (y ∈ J ∧ x ∈ y)))

include U in
def Test.CofSelected {J r : A → ZFSet.{u}}
    (hJ : Slot c J) (hr : Slot c r) :
    Test c (fun w => CofSelected (J w) (r w)) :=
  (Test.every U hr (Test.someIn U hr.up (Test.and (Test.mem Slot.new hJ.up.up) (Test.mem Slot.new.up Slot.new))))

def RangeAt (D V r : ZFSet.{u}) : Prop :=
  (∃ i ∈ D, pair i r ∈ V)

include U in
def Test.RangeAt {D V r : A → ZFSet.{u}}
    (hD : Slot c D) (hV : Slot c V) (hr : Slot c r) :
    Test c (fun w => RangeAt (D w) (V w) (r w)) :=
  (Test.someIn U hD (Test.edge U Slot.new hr.up hV.up))

def InfinitePart (N D V J r o : ZFSet.{u}) : Prop :=
  (∃ s ∈ N, (Next N r s ∧ ((RangeAt D V r → (∃ t ∈ N, (Next N s t ∧ PowerSize N r t))) ∧ (((¬ RangeAt D V r)
    → PowerSize N r s) ∧ ((r ∈ J → Minimum N .unrestricted r s) ∧ ((¬ r ∈ J) → Minimum N .unrestricted r
    o))))))

include U in
def Test.InfinitePart {D V J r o : A → ZFSet.{u}}
    (hD : Slot c D) (hV : Slot c V) (hJ : Slot c J) (hr : Slot c r) (ho : Slot c o) :
    Test c (fun w => InfinitePart N (D w) (V w) (J w) (r w) (o w)) :=
  (Test.ex (Test.and (Test.next U hr.up Slot.new) (Test.and (Test.imp (Test.RangeAt U hD.up hV.up hr.up)
    (Test.ex (Test.and (Test.next U Slot.new.up Slot.new) (Test.PowerSize U hr.up.up Slot.new)))) (Test.and
    (Test.imp (Test.not (Test.RangeAt U hD.up hV.up hr.up)) (Test.PowerSize U hr.up Slot.new)) (Test.and
    (Test.imp (Test.mem hr.up hJ.up) (Test.Minimum U .unrestricted hr.up Slot.new)) (Test.imp (Test.not
    (Test.mem hr.up hJ.up)) (Test.Minimum U .unrestricted hr.up ho.up)))))))

def SingularPart (N J r o : ZFSet.{u}) : Prop :=
  (∃ s ∈ N, (Next N r s ∧ (StrongLimit N r ∧ (PowerSize N r s ∧ (Minimum N .ordinary r o ∧ (((Fixed N r ∨
    CofSelected J r) → (Minimum N .bipartite r s ∧ Minimum N .valency r s)) ∧ (((¬ (Fixed N r ∨ CofSelected
    J r)) → (Minimum N .bipartite r o ∧ Minimum N .valency r o)) ∧ ((Fixed N r → Minimum N .forest r s) ∧
    ((¬ Fixed N r) → Minimum N .forest r o)))))))))

include U in
def Test.SingularPart {J r o : A → ZFSet.{u}}
    (hJ : Slot c J) (hr : Slot c r) (ho : Slot c o) :
    Test c (fun w => SingularPart N (J w) (r w) (o w)) :=
  (Test.ex (Test.and (Test.next U hr.up Slot.new) (Test.and (Test.StrongLimit U hr.up) (Test.and
    (Test.PowerSize U hr.up Slot.new) (Test.and (Test.Minimum U .ordinary hr.up ho.up) (Test.and (Test.imp
    (Test.or (Test.Fixed U hr.up) (Test.CofSelected U hJ.up hr.up)) (Test.and (Test.Minimum U .bipartite
    hr.up Slot.new) (Test.Minimum U .valency hr.up Slot.new))) (Test.and (Test.imp (Test.not (Test.or
    (Test.Fixed U hr.up) (Test.CofSelected U hJ.up hr.up))) (Test.and (Test.Minimum U .bipartite hr.up
    ho.up) (Test.Minimum U .valency hr.up ho.up))) (Test.and (Test.imp (Test.Fixed U hr.up) (Test.Minimum U
    .forest hr.up Slot.new)) (Test.imp (Test.not (Test.Fixed U hr.up)) (Test.Minimum U .forest hr.up
    ho.up))))))))))

/-- The two local displays, strong limit, SCH, and all four singular minima. J is the set of selected successor sites. -/
def Display (N D V J : ZFSet.{u}) : Prop :=
  (∃ o ∈ N, (One o ∧ (∀ r ∈ N, ((Infinite N r → InfinitePart N D V J r o) ∧ (Singular N r → SingularPart N J r o)))))

include U in
def Test.Display {D V J : A → ZFSet.{u}}
    (hD : Slot c D) (hV : Slot c V) (hJ : Slot c J) :
    Test c (fun w => Display N (D w) (V w) (J w)) :=
  (Test.ex (Test.and (Test.One U Slot.new) (Test.all (Test.and (Test.imp (Test.Infinite U Slot.new)
    (Test.InfinitePart U hD.up.up hV.up.up hJ.up.up Slot.new Slot.new.up)) (Test.imp (Test.Singular U
    Slot.new) (Test.SingularPart U hJ.up.up Slot.new Slot.new.up))))))

end MixedBV.Ground.Relative
end
