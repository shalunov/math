import IU13BShortQuestion

namespace IU13B.ModelBT.Wadge.Projective.Short
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A D X T C R S Q U r K f b z p q x y u v : M.obj}
set_option maxHeartbeats 1200000

/-! Consequences of a shortened trace. The trace name z and the
reading b need only agree on the test. Neither appears as a parameter
of the target relation A. -/
def Trace (L : Presentation P) (A f U z p : M.obj) :=
  ∀ G, ∀ g : Generic P G, p ∈ G → ∀ x y, real M x → real M y →
    (extension L g).atPair (g.name f) (check L g x) (check L g y) →
    ((extension L g).atPair (g.name U) (g.name z) (check L g x) ↔ M.atPair A x y)

def Reads (L : Presentation P) (r K b z p q : M.obj) :=
  Refines P q p ∧ ∀ G, ∀ g : Generic P G,
    (q ∈ G → (extension L g).mem (g.name r) (g.name K)) ∧
    ((extension L g).mem (g.name r) (g.name K) → p ∈ G ∧ g.name b = g.name z)

def Free (L : Presentation P) (f q D : M.obj) :=
  ∀ x y, real M x → real M y → ¬M.mem x D →
    ∃ t, Refines P t q ∧ ∀ G, ∀ g : Generic P G, t ∈ G →
      (extension L g).atPair (g.name f) (check L g x) (check L g y)

theorem sign_congr (yes : Bool) {a b : Prop} (e : a ↔ b) : sign yes a ↔ sign yes b := by
  cases yes
  · exact not_congr e
  exact e

theorem trace_iff [Countable M.obj] (tr : Trace L A f U z p) (rd : Reads L r K b z p q)
    (fr : Free L f q D) (yes : Bool) (hx : real M x) (hy : real M y) (nx : ¬M.mem x D) :
    sign yes (M.atPair A x y) ↔ Can M yes L.carrier L.edges r K f U b x y := by
  rw [can_iff L]
  constructor
  · intro v
    obtain ⟨t,h,l⟩ := fr _ _ hx hy nx
    obtain ⟨G,g,k⟩ := generate P h.1
    have s := rd.2 _ g
    have c := s.1 (g.weaker _ k _ h)
    obtain ⟨m,e⟩ := s.2 c
    have graph := l _ g k
    refine ⟨G,g,c,graph,?_⟩
    rw [e]
    exact (sign_congr yes (tr _ g m _ _ hx hy graph)).mpr v
  rintro ⟨G,g,c,graph,v⟩
  obtain ⟨m,e⟩ := (rd.2 _ g).2 c
  rw [e] at v
  exact (sign_congr yes (tr _ g m _ _ hx hy graph)).mp v

theorem question_sets (yes : Bool) (r K f U b : M.obj) :
    ∃ W, M.Rel (M.power M.omega) (M.power M.omega) W
      (Can M yes L.carrier L.edges r K f U b) := by
  exact M.relate (M.power M.omega) (M.power M.omega)
    (push L.carrier (push L.edges (push r (push K (push f (push U (M.env b)))))))
    (fun s => Can M yes (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (by apply dCan)

theorem signed_rows [Countable M.obj] (tr : Trace L A f U z p) (rd : Reads L r K b z p q)
    (fr : Free L f q D) (yes : Bool) :
    ∃ W, M.Rel (M.power M.omega) (M.power M.omega) W
      (Can M yes L.carrier L.edges r K f U b) ∧
      ∀ x y, real M x → real M y → ¬M.mem x D → (M.atPair W x y ↔ sign yes (M.atPair A x y)) := by
  obtain ⟨W,h⟩ := question_sets L yes r K f U b
  exact ⟨W,h,fun _ _ hx hy nx => (h.2 _ _ hx hy).trans (trace_iff L tr rd fr yes hx hy nx).symm⟩

theorem sections_neg (sigma : Generated M (M.power M.omega) T C)
    (prod : M.Product (M.power M.omega) (M.power M.omega) X)
    (sec : Sections M (M.power M.omega) C A) (co : complement M X A Q) :
    Sections M (M.power M.omega) C Q := by
  intro x hx
  obtain ⟨Y,m,s⟩ := sec x hx
  obtain ⟨Z,n,t⟩ := sigma.sigma.compl _ m
  refine ⟨Z,n,fun y => (t _).trans (and_congr_right ?_)⟩
  intro hy
  rw [s,and_iff_right hy]
  exact (and_iff_right ((prod _).mpr ⟨x,y,hx,hy,rfl⟩)).symm.trans (co _).symm

theorem signed_definitions [Countable M.obj] (tr : Trace L A f U z p) (rd : Reads L r K b z p q)
    (fr : Free L f q D) (top : ∀ V, M.mem V T ↔ CantorOpen M V)
    (sigma : Generated M (M.power M.omega) T C)
    (prod : M.Product (M.power M.omega) (M.power M.omega) X)
    (sec : Sections M (M.power M.omega) C A) (co : complement M X A Q)
    (sm : M.AtMost D M.omega) (sub : M.sub D (M.power M.omega))
    (h : ∀ yes, ∃ R, OpenMatrix M R ∧ ∀ x y, real M x → real M y →
      (Can M yes L.carrier L.edges r K f U b x y ↔ ∃ a, M.Map a M.omega M.omega ∧
        ∀ t, M.Map t M.omega M.omega → matrix M R x y a t)) :
    SigmaTwo M A ∧ SigmaTwo M Q := by
  obtain ⟨R,o,i⟩ := h true
  obtain ⟨S,l,j⟩ := h false
  refine ⟨Columns.correct top sigma sec sm sub o ?_,
    Columns.correct top sigma (sections_neg sigma prod sec co) sm sub l ?_⟩
  · intro x y hx hy nx
    exact (trace_iff L tr rd fr true hx hy nx).trans (i _ _ hx hy)
  intro x y hx hy nx
  exact (co _).trans ((and_iff_right ((prod _).mpr ⟨x,y,hx,hy,rfl⟩)).trans
    ((trace_iff L tr rd fr false hx hy nx).trans (j _ _ hx hy)))

end IU13B.ModelBT.Wadge.Projective.Short
