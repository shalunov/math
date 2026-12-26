import Windows622Bridge

open IU16410 IU823FO IU622F Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
universe u
namespace IU621.Fusion
variable {M : Model.{u}} {x y a b f F C P W : M.obj} {m n i v w : N M}

theorem twoIndices (i : N M) (hi : i < S 1) : i = 0 ∨ i = 1 := by
  rcases ltS.mp hi with rfl|e
  · exact .inr rfl
  · exact .inl ((ltS.mp (show i < S 0 from e)).resolve_right (lt0 _))

theorem tableDense (h : ZF M.toSets) (cf : Cover M.toSets (Cantor M.toSets) F)
    (test : ∀ m j w : N M, Cell W m j w ↔ PassTwo M F m j w) : Dense (M := M) W := by
  intro m j v
  by_cases one : m = 1
  · subst m
    obtain ⟨x,hx,ex⟩ := matching (look v 0)
    obtain ⟨y,hy,ey⟩ := matching (look v 1)
    obtain ⟨k,hk,lk,rk⟩ := h.upper (lo (look v 0)).ok (lo (look v 1)).ok
    obtain ⟨a,b,n,ha,hb,hn,kn,xa,yb,no⟩ := cf.2 _ j.ok _ _ _ hx hy hk
    let l : N M := ⟨n,hn⟩
    have sub {i : N M} (ik : M.sub i.v k) : i ≤ l := by
      rcases total i l with e|e
      · exact e
      · exact (h.irrefl n (kn _ (ik _ e))).elim
    obtain ⟨r,pr,er⟩ := extendWord ha (ex.restrict (xa.cut lk)) (sub lk)
    obtain ⟨s,ps,es⟩ := extendWord hb (ey.restrict (yb.cut rk)) (sub rk)
    let word := fun i : N M => if i = 0 then r else s
    have inside : Inside word := graph_exists (by unfold word; fw)
    let w := tab (S 1) word
    have w0 : look w 0 = r :=
      (look_tab inside (ltS.mpr (zle _))).trans (ite_eq_left rfl)
    have w1 : look w 1 = s := (look_tab inside (next _)).trans (ite_eq_right nz)
    refine ⟨w,(test _ _ _).mpr ?_,?_⟩
    · intro _ z t hz ht e' d'
      rw [w0] at e'
      rw [w1] at d'
      rw [readEq h cf.1 j.ok]
      exact no _ _ hz ht (er _ e') (es _ d')
    · intro i hi
      rcases twoIndices i hi with rfl|rfl
      · rw [w0]; exact pr
      · rw [w1]; exact ps
  · exact ⟨v,(test _ _ _).mpr (fun e => (one e).elim),fun _ _ => Pre.refl _⟩

theorem pairHit (g : Generic M W P) (hx : M.mem x P) (hy : M.mem y P) (ne : x ≠ y)
    (j : N M) : ∃ w, Cell W 1 j w ∧ IU622F.Fits M x (look w 0) ∧ IU622F.Fits M y (look w 1) := by
  obtain ⟨r,mr,_,p⟩ := IU622.extend (zf M) (IU622.empty_map (zf M) P) hx
  obtain ⟨t,mt,sub,q⟩ := IU622.extend (zf M) mr hy
  have u : read M t M.empty = x := (IU622.value (zf M) mt (x:=M.empty) (y:=x) (sub _ p)).2.symm
  have v : read M t M.one = y := (IU622.value (zf M) mt q).2.symm
  have inj : (native M).InjOn t (S (1 : N M)).v := by
    intro a b ha hb e
    change read M t a = read M t b at e
    have pair {k} (hk : M.mem k M.two) : k = M.empty ∨ k = M.one := binary.mp hk
    rcases pair ha with rfl|rfl <;> rcases pair hb with rfl|rfl
    · rfl
    · exact (ne (u.symm.trans (e.trans v))).elim
    · exact (ne (u.symm.trans (e.symm.trans v))).elim
    · rfl
  obtain ⟨w,c,e⟩ := g 1 j t mt inj
  refine ⟨w,c,?_,?_⟩
  · rw [← u]; exact e _ (ltS.mpr (zle _))
  · rw [← v]; exact e _ (next _)

theorem avoid (h : ZF M.toSets) (cf : Cover M.toSets (Cantor M.toSets) F)
    (test : ∀ m j w : N M, Cell W m j w ↔ PassTwo M F m j w)
    (g : Generic M W P) (hx : M.mem x P) (hy : M.mem y P) (ne : x ≠ y)
    (mx : M.Map x M.omega M.two) (my : M.Map y M.omega M.two)
    (ha : M.mem a (Cantor M.toSets)) (hb : M.mem b (Cantor M.toSets))
    (ex : Support M.toSets x a) (ey : Support M.toSets y b) :
    ∀ i, M.mem i M.omega → ¬ M.atPair (M.app F i) a b := by
  intro i hi
  obtain ⟨w,c,l,r⟩ := pairHit g hx hy ne ⟨i,hi⟩
  have no := (test _ _ _).mp c rfl _ _ ha hb (fitMatch h ex mx l) (fitMatch h ey my r)
  rw [← readEq h cf.1 hi]
  exact no

end IU621.Fusion
