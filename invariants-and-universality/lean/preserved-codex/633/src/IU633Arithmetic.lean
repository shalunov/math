import IU633Product
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {K X Y Z b c a x y J g : M.obj}
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

theorem subFull (s : M.sub Y X) (h : into M X Y) : (model M).full X Y := by
  obtain ⟨g,eg⟩ := h
  let P z := (∀ x, M.mem x X → ¬ M.mem x Y → M.mem x z) ∧
    ∀ x, M.mem x X → M.mem x z → M.mem (read M g x) z
  let C x := ∀ z, P z → M.mem x z
  have d : D (base M) C := by unfold C P; fo
  have l {x} (hx : M.mem x X) (n : ¬ C x) : M.mem x Y :=
    Classical.byContradiction fun v => n fun _ u => u.1 _ hx v
  have r {x} (hx : M.mem x X) (v : C x) : C (read M g x) :=
    fun z u => u.2 x hx (v z u)
  have a {x} (hx : M.mem x X) := read_mem (M:=M) eg.1 hx
  let f x := if C x then read M g x else x
  have df : V (base M) f := V.ite d ((V.const g).rd (V.root M)) (V.root M)
  obtain ⟨k,hk,u⟩ := formEmb (X:=X) (Y:=Y) df (by
    intro x hx; unfold f; split
    · exact (a hx).1
    next n => exact l hx n) (by
    intro x y hx hy eq
    unfold f at eq
    split at eq <;> rename_i v <;> split at eq <;> rename_i w
    · have t := (a hx).2
      rw [eq] at t
      exact eg.2 _ _ _ t (a hy).2
    · exact (w (eq ▸ r hx v)).elim
    · exact (v (eq.symm ▸ r hy w)).elim
    · exact eq)
  refine ⟨s,k,hk,fun y hy => ?_⟩
  by_cases v : C y
  · apply Classical.byContradiction
    intro n
    obtain ⟨Z,hz⟩ := sep X (d.and ((V.root M).eq (V.const y)).neg)
    have b : P Z := by
      constructor
      · intro x hx t
        exact (hz _).mpr ⟨hx,fun z p => p.1 _ hx t,fun e => t (e.symm ▸ hy)⟩
      · intro x hx t
        have cx := ((hz _).mp t).2.1
        refine (hz _).mpr ⟨s _ (a hx).1,r hx cx,fun e => n ⟨x,hx,?_⟩⟩
        have w := u x hx
        unfold f at w; rw [ite_eq_left cx,e] at w; exact w
    exact ((hz _).mp (v Z b)).2.2 rfl
  · have w := u y (s _ hy)
    unfold f at w; rw [ite_eq_right v] at w
    exact ⟨_,s _ hy,w⟩

theorem absorb (k : (model M).ordinal K) (t : M.mem b K) (inf : M.mem M.omega b) :
    into M (cart M b M.omega) b := by
  apply Classical.byContradiction
  intro bad
  have d : V (base M) (fun x => cart M x M.omega) := by
    unfold cart; apply V.pick (V.const _); fo
  obtain ⟨Z,hz⟩ := sep K (((V.const M.omega).mem (V.root M)).and
    (intoDef d (V.root M)).neg)
  obtain ⟨a,ha,la⟩ := k.2 Z (fun _ h => ((hz _).mp h).1) ⟨b,(hz b).mpr ⟨t,inf,bad⟩⟩
  obtain ⟨aK,oa,n⟩ := (hz _).mp ha
  have ka := ordBelow k aK
  rcases dichotomy (lexOrdered ka) ka with h|⟨x,hx,ix⟩
  · exact n h
  obtain ⟨p,i,rfl,hp,_⟩ := (cart_spec (M:=M) _ _ _).mp hx
  have red (c) (hc : M.mem c a) (s : M.sub p c) (z : M.mem M.empty c)
      (w : into M (cart M c M.omega) c) : False := by
    have j := compose ix (lexSmall s z i)
    have e := compose j w
    exact n (compose (prodInto e (incl (fun _ h => h))) (compose w (incl (ka.1 _ hc).1)))
  rcases ordChain ka hp oa with h|h|h
  · exact red _ oa (by rw [h]; exact fun _ x => x) M.infinity.1.1 (nn M)
  · exact red _ oa ((ka.1 _ oa).2 _ h) M.infinity.1.1 (nn M)
  · apply red p hp (fun _ x => x) ((ka.1 _ hp).2 _ h _ M.infinity.1.1)
    apply Classical.byContradiction
    intro u
    rcases la _ ((hz _).mpr ⟨(k.1 _ aK).1 _ hp,h,u⟩) with e|e
    · rw [e] at hp; exact (model M).asym _ _ hp hp
    exact (model M).asym _ _ e hp

theorem thin (k : (model M).ordinal K) (o : M.mem M.omega K) (t : M.mem b K) :
    small M K (cart M M.omega b) := by
  rcases ordChain k t o with h|h|h
  · rw [h]; exact ⟨_,o,nn M⟩
  · exact ⟨_,o,compose (prodInto (incl (fun _ x => x)) (incl ((k.1 _ o).2 _ h))) (nn M)⟩
  · exact ⟨_,t,compose (swapInto M.omega b) (absorb k t h)⟩

theorem narrow (k : (model M).ordinal K) (o : M.mem M.omega K)
    (t : M.mem b K) (e : into M X (cart M M.omega b)) : small M K X := by
  obtain ⟨c,hc,w⟩ := thin k o t
  exact ⟨_,hc,compose e w⟩
end IU633FO
