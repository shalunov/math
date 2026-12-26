import IU4102RawAddressRun
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def PayloadTyping (B S T i d : V) : Prop :=
  (void i → d ∈ B) ∧ ((∃ j, succ j i) → d ∈ S) ∧ (lim i → d ∈ T)

def payloadTypingF (B S T i d : Nat) : F :=
  both (.imp (voidF i) (.mem d B))
    (both (.imp (ex (succF 0 (i+1))) (.mem d S))
      (.imp (limF i) (.mem d T)))

theorem payloadTypingS (s : Nat → V) (B S T i d : Nat) :
    sat (payloadTypingF B S T i d) s ↔ PayloadTyping (s B) (s S) (s T) (s i) (s d) := by
  simp only [payloadTypingF,PayloadTyping,andS,sat,exS,succS,limS,voidS,push]

def PayloadTypes (B S T D : V) : Prop := ∀ i d, val D i d → PayloadTyping B S T i d

def payloadTypesF (B S T D : Nat) : F :=
  .all (.all (.imp (valF (D+2) 1 0) (payloadTypingF (B+2) (S+2) (T+2) 1 0)))

theorem payloadTypesS (s : Nat → V) (B S T D : Nat) :
    sat (payloadTypesF B S T D) s ↔ PayloadTypes (s B) (s S) (s T) (s D) := by
  simp only [payloadTypesF,PayloadTypes,sat,valS,payloadTypingS,push]

theorem unionOfTwo (H : ZF V) (X Y : V) :
    ∃ Z : V, ∀ z : V, z ∈ Z ↔ z ∈ X ∨ z ∈ Y := by
  obtain ⟨duo,h⟩ := H.2.2.2.1 X Y
  obtain ⟨Z,e⟩ := H.2.2.2.2.1 duo
  refine ⟨Z,fun z => (e z).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,b,r⟩
    rcases (h x).mp b with e|e
    · exact .inl (e ▸ r)
    · exact .inr (e ▸ r)
  · exact fun b => b.elim (fun x => ⟨X,(h X).mpr (.inl rfl),x⟩)
      (fun y => ⟨Y,(h Y).mpr (.inr rfl),y⟩)

theorem rawPayloadSpaces (H : ZF V) {w : V} (hw : omega w) :
    ∃ B S T : V, (∀ d : V, d ∈ B ↔ graph d (el w) (fun x => graph x (el w) Bits)) ∧
      (∀ d : V, d ∈ S ↔ graph d (el w) (fun x => sub x w)) ∧
      (∀ d : V, d ∈ T ↔ graph d (el w) (fun x => maps x w w)) := by
  obtain ⟨z,zw,z'⟩ := hw.1.1
  obtain ⟨o,_,zo⟩ := hw.1.2 z zw
  obtain ⟨N,n⟩ := H.2.2.2.1 z o
  obtain ⟨R,r⟩ := graphSpace H w N
  have baseEq : (fun x => graph x (el w) Bits) = el R := by
    funext x
    apply propext
    have n' : (Bits : V → Prop) = el N := funext fun y => propext (binaryCarrier H z' zo n y).symm
    rw [n']
    exact (r x).symm
  obtain ⟨U,u⟩ := H.2.2.2.2.2.1 w
  have sEq : (fun x => sub x w) = el U := funext fun x => propext (u x).symm
  obtain ⟨P,hP⟩ := graphSpace H w w
  have tEq : (fun x => maps x w w) = el P := funext fun x => propext (hP x).symm
  obtain ⟨B,b⟩ := graphSpace H w R
  obtain ⟨S,s⟩ := graphSpace H w U
  obtain ⟨T,t⟩ := graphSpace H w P
  exact ⟨B,S,T,fun d => (b d).trans (by rw [baseEq]; rfl),
    fun d => (s d).trans (by rw [sEq]; rfl),fun d => (t d).trans (by rw [tEq]; rfl)⟩

/-- The actual internal set of all raw diagrams below a. Nothing is
discarded because of repeated values, empty edges, or repeated paths. -/
theorem rawAddressProduct (H : ZF V) {w a : V} (hw : omega w) :
    ∃ X : V, ∀ D : V, D ∈ X ↔ RawAddressData w a D := by
  obtain ⟨B,S,T,b,s,t⟩ := rawPayloadSpaces H hw
  obtain ⟨Y,eY⟩ := unionOfTwo H B S
  obtain ⟨Z,eZ⟩ := unionOfTwo H Y T
  obtain ⟨U,eU⟩ := graphSpace H a Z
  obtain ⟨X,eX⟩ := sep H U (PayloadTypes B S T) (payloadTypesF 1 2 3 0)
    (push B (push S fun _ => T)) (by intro; simp only [payloadTypesS,push])
  refine ⟨X,fun D => (eX D).trans ⟨?_,?_⟩⟩
  · rintro ⟨DU,dt⟩
    have gd := (eU D).mp DU
    exact ⟨retype gd (fun _ _ _ => trivial),fun i d kd zi => (b d).mp ((dt i d kd).1 zi),
      fun i j d kd sj => (s d).mp ((dt i d kd).2.1 ⟨j,sj⟩),
      fun i d kd li => (t d).mp ((dt i d kd).2.2 li)⟩
  · intro rd
    have ty : PayloadTypes B S T D := by
      intro i d v
      exact ⟨fun z => (b d).mpr (rd.base i d v z),
        fun ⟨j,sj⟩ => (s d).mpr (rd.successor i j d v sj),fun l => (t d).mpr (rd.limit i d v l)⟩
    refine ⟨(eU D).mpr (retype rd.family (fun i d v => ?_)),ty⟩
    by_cases zi : void i
    · exact (eZ d).mpr (.inl ((eY d).mpr (.inl ((ty i d v).1 zi))))
    by_cases si : ∃ j, succ j i
    · exact (eZ d).mpr (.inl ((eY d).mpr (.inr ((ty i d v).2.1 si))))
    · exact (eZ d).mpr (.inr ((ty i d v).2.2 ⟨zi,si⟩))

end IU4102.Native
