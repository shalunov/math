import History872

/-!
The index game and the array lemma, with all arrays actual sets of the
structure. Player II writes a natural stream directly. Binary streams are
an internal subspace. Unused indices are handled by a vacuous test, so
there is no default element of the index set or target to choose.
-/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)
def Injects (e I J : V) := M.IsFun e I J ∧
  ∀ i j n, M.App e i n → M.App e j n → i = j
def Countable (I : V) := ∃ e, M.Injects e I M.N
def Constant (o n : V) := ∀ i, M.E i M.N → M.App o i n
def Lifts (I q c d : V) := ∀ i, M.E i I → ∀ x, M.App c i x →
  ∀ y, M.App d i y → M.App q x y

namespace Model
variable {M} (h : M.Model) {n I J X Y Q D A S o r i j : V}
noncomputable def tape (h : M.Model) := h.space M.N (M.succ (M.succ M.zero))
noncomputable def reals (h : M.Model) := h.space M.N M.N

theorem tape_sub : M.Sub h.tape h.reals := by
  have hb : M.Sub (M.succ (M.succ M.zero)) M.N := by
    intro y hy
    rcases h.succ.mp hy with hy | rfl
    · rcases h.succ.mp hy with hy|rfl
      · exact (h.empty hy).elim
      · exact h.ind.1
    · exact h.ind.2 _ h.ind.1
  intro x hx
  have hf := h.space_iff.mp hx
  apply h.space_iff.mpr
  constructor
  · intro t ht
    obtain ⟨a,b,ha,hb',e⟩ := hf.1 _ ht
    exact ⟨a,b,ha,hb _ hb',e⟩
  · intro i hi
    obtain ⟨b,hb',e,u⟩ := hf.2 _ hi
    exact ⟨b,hb _ hb',e,u⟩

theorem const_stream (hn : M.E n M.N) : ∃ o, M.E o h.reals ∧ M.Constant o n := by
  obtain ⟨o,ho,ha⟩ := h.function M.N M.N (fun _ v => v = n) (by zf_form)
    (fun _ _ => ⟨n,hn,rfl,fun _ _ e => e⟩)
  exact ⟨o,h.space_iff.mpr ho,fun i hi => (ha _ _).mpr ⟨hi,hn,rfl⟩⟩

theorem const_unique {o' : V} (ho : M.E o h.reals) (ho' : M.E o' h.reals)
    (hc : M.Constant o n) (hc' : M.Constant o' n) : o = o' := by
  apply h.fun_ext (h.space_iff.mp ho) (h.space_iff.mp ho')
  intro i hi y hy
  rw [h.app_unique (h.space_iff.mp ho) hy (hc i hi)]
  exact hc' i hi

/-- W is a set obtained by separation in the model. Every legal response
of the strategy for II supplies a witness for the index actually played. -/
theorem index_game (ad : h.AD) (A : V)
    (total : ∀ n, M.E n M.N → ∃ y, M.E y h.reals ∧ M.App A n y) :
    ∃ S, M.Strat true S ∧ ∀ x, M.E x h.reals → ∀ y, M.E y h.reals →
      M.Follows true S x y → ∀ n, M.App x M.zero n → M.App A n y := by
  obtain ⟨W,hW,t⟩ := h.graph h.reals h.reals
    (fun x y => ∃ n, M.App x M.zero n ∧ ¬ M.App A n y) (by zf_form)
  rcases ad W hW with ⟨s,hs,win⟩ | ⟨s,hs,win⟩
  · obtain ⟨z,hz,_⟩ := h.const_stream h.ind.1
    obtain ⟨x,hx,fx,_⟩ := h.response hs hz
    obtain ⟨n,hn,xn,_⟩ := (h.space_iff.mp hx).2 _ h.ind.1
    obtain ⟨y,hy,ay⟩ := total n hn
    obtain ⟨x',hx',fx',_⟩ := h.response hs hy
    obtain ⟨k,xk,no⟩ := ((t x' y).mp (win x' hx' y hy fx')).2.2
    exact (no ((h.first_move hs hx hx' fx fx' xn xk) ▸ ay)).elim
  · refine ⟨s,hs,fun x hx y hy f n xn => Classical.byContradiction fun no => ?_⟩
    exact win x hx y hy f ((t x y).mpr ⟨hx,hy,n,xn,no⟩)

/-- The response operator exists as a function graph on the internal reals. -/
theorem play_graph {b : Bool} (hs : M.Strat b S) :
    ∃ p, M.IsFun p h.reals h.reals ∧ ∀ x y, M.App p x y ↔
      M.E x h.reals ∧ M.E y h.reals ∧ M.Follows b S x y :=
  h.function _ _ (M.Follows b S) (FO.follows b .c (.prev .root) .last)
    (fun _ ho => h.response hs ho)

theorem countable_real_choice (ad : h.AD) (hi : M.Countable I)
    (hx : M.Sub X h.reals) (A : V)
    (total : ∀ i, M.E i I → ∃ y, M.E y X ∧ M.App A i y) :
    ∃ c, M.IsFun c I X ∧ ∀ i y, M.App c i y → M.App A i y := by
  obtain ⟨e,he,inj⟩ := hi
  obtain ⟨B,_,eb⟩ := h.graph M.N h.reals
    (fun n y => ∀ i, M.App e i n → M.E y X ∧ M.App A i y) (by zf_form)
  have bt : ∀ n, M.E n M.N → ∃ y, M.E y h.reals ∧ M.App B n y := by
    intro n hn
    by_cases k : ∃ i, M.App e i n
    · obtain ⟨i,ei⟩ := k
      obtain ⟨y,hy,ay⟩ := total i (h.app_mem he ei).1
      refine ⟨y,hx _ hy,(eb _ _).mpr ⟨hn,hx _ hy,?_⟩⟩
      intro j ej
      rw [inj j i n ej ei]
      exact ⟨hy,ay⟩
    · obtain ⟨z,hz,_⟩ := h.const_stream hn
      exact ⟨z,hz,(eb _ _).mpr ⟨hn,hz,fun i ei => (k ⟨i,ei⟩).elim⟩⟩
  obtain ⟨s,hs,win⟩ := h.index_game ad B bt
  obtain ⟨p,hp,ep⟩ := h.play_graph hs
  let spec := fun i y => ∃ n o, M.App e i n ∧ M.Constant o n ∧ M.App p o y
  have t : ∀ i, M.E i I → ∃ y, M.E y X ∧ spec i y ∧ ∀ z, M.E z X → spec i z → z = y := by
    intro i hii
    obtain ⟨n,hn,ei,_⟩ := he.2 i hii
    obtain ⟨o,ho,co⟩ := h.const_stream hn
    obtain ⟨y,hy,oy,_⟩ := hp.2 o ho
    have by' := win o ho y hy ((ep o y).mp oy).2.2 n (co _ h.ind.1)
    refine ⟨y,(((eb _ _).mp by').2.2 i ei).1,⟨n,o,ei,co,oy⟩,?_⟩
    rintro z _ ⟨m,o',em,co',oz⟩
    obtain rfl := h.app_unique he em ei
    obtain rfl := h.const_unique (h.app_mem hp oz).1 ho co' co
    exact h.app_unique hp oz oy
  obtain ⟨c,hc,ec⟩ := h.function I X spec (by unfold spec Constant; zf_form) t
  refine ⟨c,hc,?_⟩
  intro i y cy
  obtain ⟨n,o,ei,co,oy⟩ := ((ec _ _).mp cy).2.2
  obtain ⟨ho,hy,fo⟩ := (ep _ _).mp oy
  exact (((eb _ _).mp (win o ho y hy fo n (co _ h.ind.1))).2.2 i ei).2

theorem array_surjective (ad : h.AD) (hi : M.Countable I)
    (hq : M.Cover Q h.tape D) {d : V} (hd : M.IsFun d I D) :
    ∃ c, M.IsFun c I h.tape ∧ M.Lifts I Q c d := by
  obtain ⟨A,_,ha⟩ := h.graph I h.tape (fun i x => ∃ y, M.App d i y ∧ M.App Q x y)
    (by zf_form)
  have tot : ∀ i, M.E i I → ∃ x, M.E x h.tape ∧ M.App A i x := by
    intro i hii
    obtain ⟨y,hy,dy,_⟩ := hd.2 i hii
    obtain ⟨x,hx,qx⟩ := hq.2 _ hy
    exact ⟨x,hx,(ha i x).mpr ⟨hii,hx,y,dy,qx⟩⟩
  obtain ⟨c,hc,ac⟩ := h.countable_real_choice ad hi h.tape_sub A tot
  refine ⟨c,hc,fun i _ x cx y dy => ?_⟩
  obtain ⟨z,dz,qz⟩ := ((ha i x).mp (ac _ _ cx)).2.2
  exact (h.app_unique hd dz dy) ▸ qz

/-- Complete array quantification on the two *internal* function spaces.
The code-to-quotient array map is itself one set. -/
theorem array_cover (ad : h.AD) (hi : M.Countable I) (hq : M.Cover Q h.tape D) :
    ∃ r, M.Cover r (h.space I h.tape) (h.space I D) ∧
      ∀ c d, M.App r c d ↔ M.IsFun c I h.tape ∧ M.IsFun d I D ∧ M.Lifts I Q c d := by
  have tot : ∀ c, M.E c (h.space I h.tape) → ∃ d, M.E d (h.space I D) ∧ M.Lifts I Q c d ∧
      ∀ e, M.E e (h.space I D) → M.Lifts I Q c e → e = d := by
    intro c hc
    have cf := h.space_iff.mp hc
    let p := fun i y => ∃ x, M.App c i x ∧ M.App Q x y
    have t : ∀ i, M.E i I → ∃ y, M.E y D ∧ p i y ∧ ∀ z, M.E z D → p i z → z = y := by
      intro i hii
      obtain ⟨x,hx,cx,_⟩ := cf.2 i hii
      obtain ⟨y,hy,qy,_⟩ := hq.1.2 _ hx
      refine ⟨y,hy,⟨x,cx,qy⟩,?_⟩
      rintro z _ ⟨u,cu,qu⟩
      obtain rfl := h.app_unique cf cx cu
      exact h.app_unique hq.1 qu qy
    obtain ⟨d,hd,ed⟩ := h.function I D p (by unfold p; zf_form) t
    refine ⟨d,h.space_iff.mpr hd,?_,?_⟩
    · intro i _ x cx y dy
      obtain ⟨u,cu,qu⟩ := ((ed i y).mp dy).2.2
      exact (h.app_unique cf cu cx) ▸ qu
    · intro e he le
      apply h.fun_ext (h.space_iff.mp he) hd
      intro i hii y ey
      obtain ⟨x,_,cx,_⟩ := cf.2 _ hii
      exact (ed _ _).mpr ⟨hii,(h.app_mem (h.space_iff.mp he) ey).2,x,cx,le i hii x cx y ey⟩
  obtain ⟨r,hr,er⟩ := h.function _ _ (M.Lifts I Q) (by unfold Lifts; zf_form) tot
  refine ⟨r,⟨hr,?_⟩,fun c d => ?_⟩
  · intro d hd
    obtain ⟨c,hc,l⟩ := h.array_surjective ad hi hq (h.space_iff.mp hd)
    exact ⟨c,h.space_iff.mpr hc,(er c d).mpr ⟨h.space_iff.mpr hc,hd,l⟩⟩
  · rw [er,h.space_iff,h.space_iff]

end Model
end IU872.ZF.Ops
