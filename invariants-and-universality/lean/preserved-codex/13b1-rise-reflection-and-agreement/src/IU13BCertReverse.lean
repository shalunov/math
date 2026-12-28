import IU13BCertOrder

namespace IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


open Candidate IU11121.Forcing.Syntax

def LocalAsk (M : ZFCModel.{0}) (yes : Bool) (C E r K f U b x y t : M.obj) :=
  ∃ o : Ordered M C E, (∃ G, Generic (poset o) G ∧ t ∈ G) ∧
    ∀ G, ∀ g : Generic (poset o) G, t ∈ G →
      Ask (presentation o) g yes r K f U b x y

def Realized (M : ZFCModel.{0}) (yes : Bool) (θ : Formula) (w x y : M.obj) :=
  ∃ T C E r K f U b t, M.isTrans T ∧ M.Equinum M.omega T ∧ M.sub M.omega T ∧
    M.mem x T ∧ M.mem y T ∧ M.mem w T ∧ M.mem C T ∧ M.mem E T ∧ M.mem r T ∧
    M.mem K T ∧ M.mem f T ∧ M.mem U T ∧ M.mem b T ∧ M.mem t T ∧
    Sat M T M.mem (data M C E r K f U b x y w) θ ∧
    Record M yes C E r K f U b x y t ∧ LocalAsk M yes C E r K f U b x y t

theorem local_ask [Countable M.obj] {yes : Bool} (o : Ordered M C E)
    (h : Record M yes C E r K f U b x y t) :
    LocalAsk M yes C E r K f U b x y t := by
  refine ⟨o,generate (poset o) ?_,fun _ g m => sound (presentation o) g m h⟩
  obtain ⟨_,_,_,_,_,_,_,m,_⟩ := h
  exact m

/-- A single fixed formula works on all transitive candidates in this
ambient model. Its hit gives a *condition in the candidate* and a
certificate for every actual generic through it on the decoded order. -/
theorem compiler [Countable M.obj] (yes : Bool) :
    ∃ ψ : Formula, (∀ s, ψ.holds M.mem s ↔ Asserts M yes s) ∧
      ∀ θ x y w, Reports M θ ψ x y w → Realized M yes θ w x y := by
  obtain ⟨φ,h,u⟩ := upOrder M 6 5
  obtain ⟨ζ,k,v⟩ := upRecord M yes 7 6 5 4 3 2 1 8 9 0
  refine ⟨both φ (ex ζ),?_,?_⟩
  · intro s
    rw [holds_both,holds_ex]
    exact and_congr (h s) (exists_congr fun t => k (push t s))
  rintro θ x y w ⟨T,tr,z,l,hx,hy,hw,C,c,E,e,r,a,K,m,f,i,U,j,b,d,H,hψ⟩
  let s := data M C E r K f U b x y w
  have ins : Inside M T s := by
    rintro (_|_|_|_|_|_|_|_|_|n)
    · exact d
    · exact j
    · exact i
    · exact m
    · exact a
    · exact e
    · exact c
    · exact hx
    · exact hy
    exact hw
  obtain ⟨o,hz⟩ := (sat_both M T s _ _).mp hψ
  obtain ⟨t,ht,q⟩ := (sat_ex M T s _).mp hz
  have w' := v _ tr _ (extend ins ht) q
  exact ⟨T,C,E,r,K,f,U,b,t,tr,z,l,hx,hy,hw,c,e,a,m,i,j,d,ht,H,w',
    local_ask (u _ tr s ins o) w'⟩

theorem positive [Countable M.obj] {yes : Bool} {θ ψ : Formula}
    (d : ∀ s, ψ.holds M.mem s ↔ Asserts M yes s)
    (hw : real M w) (hx : real M x) (hy : real M y)
    (schema : θ.holds M.mem (data M L.carrier L.edges r K f U b x y w))
    (m : Can M yes L.carrier L.edges r K f U b x y) : Reports M θ ψ x y w := by
  apply (reports_iff _ _ _ _ _ _).mpr
  apply Down.downward _ hw hx hy
  unfold sentence
  simp only [holds_ex,holds_both]
  exact ⟨L.carrier,L.edges,r,K,f,U,b,schema,(d _).mpr ((asserts_iff L _ _ _ _ _ _ _ _ _).mpr m)⟩

end IU13B.ModelBT.Wadge.Projective.Short.Certificate
