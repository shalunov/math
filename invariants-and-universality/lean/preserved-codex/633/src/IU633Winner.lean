import IU633Game
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO.PerfectGame
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {X : M.obj} {s p q : Fn M} {x y r t : Real M}
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

def follows (s p : Fn M) (x : Real M) := ∀ n, p n = s (cp n (history p (bit x) n))
theorem followsDef {a : Γ → Fn M} {b : Γ → Real M} (h : Inside s)
    (v : FnV C a) (d : RV C b) : D C (fun z => follows s (a z) (b z)) := by
  unfold follows; apply D.allN
  have n := Num.norm (V.last C)
  exact (v.up.call n).eq ((FnV.fixed h).call (n.cp (Num.history v.up d.up.bit n)))

theorem sync (ip : Inside p) (iq : Inside q) (a : follows s p x) (b : follows s q y)
    (l : matchPlay p (bit x) r) (j : matchPlay q (bit y) t)
    (h : x = y ∨ r = t) : x = y ∧ r = t := by
  have step {i} (e : history p (bit x) i = history q (bit y) i) :
      p i = q i ∧ bit x i = bit y i := by
    have eq := (a i).trans ((congrArg (fun z => s (cp i z)) e).trans (b i).symm)
    refine ⟨eq,?_⟩
    rcases h with rfl|rfl
    · rfl
    · rw [← bit_bool x i,← bit_bool y i,← (l i).2.2,← (j i).2.2,eq]
  have hist (n : N M) : history p (bit x) n = history q (bit y) n := by
    apply D.ind (r:=fun i => history p (bit x) i = history q (bit y) i) _
      ((hist_zero ip (bitIn _)).trans (hist_zero iq (bitIn _)).symm) _ n
    · have z := Num.norm (V.root M)
      exact (Num.history (FnV.fixed ip) (FnV.fixed (bitIn _)) z).eq
        (Num.history (FnV.fixed iq) (FnV.fixed (bitIn _)) z)
    intro i ih
    rw [hist_s ip (bitIn _),hist_s iq (bitIn _),ih,(step ih).1,(step ih).2]
  refine ⟨Real.by_bit (fun i => (step (hist i)).2), Real.by_bit fun i => ?_⟩
  rw [(l (S i)).2.1 _ (tll (next i) (l _).1),(j (S i)).2.1 _ (tll (next i) (j _).1),
    (step (hist (S i))).1]

def produces (X : M.obj) (s : Fn M) (r : Real M) (y : M.obj) :=
  ∃ f, Graph (val M f) f ∧ follows s (val M f) r ∧
    ∃ x : Real M, y = x.v ∧ M.mem x.v X ∧ matchPlay (val M f) (bit r) x
def outputOf (X : M.obj) (s : Fn M) (z : M.obj) :=
  pick M.empty (produces X s (view M z))

theorem outputDef (X : M.obj) (h : Inside s) : V (base M) (outputOf X s) := by
  unfold outputOf; apply V.pick (V.const _)
  unfold produces
  apply D.ex; apply D.and; · fw
  apply D.and
  · exact followsDef h (FnV.rd (V.last _)) (RV.view (V.root _).up.up)
  apply D.exR
  have d := RV.view (V.last (base M).up.up)
  exact ((V.last _).up.up.eq d.v).and ((d.v.mem (V.const _)).and
    (matchDef (FnV.rd (V.last _).up) (RV.view (V.root _).up.up.up).bit d))

theorem firstWins (w : Forced (M:=M) X True) : into M (reals M) X := by
  obtain ⟨s,hs,k⟩ := w
  have good (z) (_hz : M.mem z (reals M)) : ∃ p x,
      Inside p ∧ follows s p (view M z) ∧ M.mem x.v X ∧ matchPlay p (bit (view M z)) x ∧
      outputOf X s z = x.v := by
    let r := view M z
    have a : Step (fun n h => s (cp n h)) := fun i j => (FnV.fixed hs).call (i.cp j)
    have b : Step (fun n _ => bit r n) := fun i _ => (FnV.fixed (bitIn r)).call i
    obtain ⟨p,q,ip,iq,h⟩ := run (a:=fun n h => s (cp n h)) (b:=fun n _ => bit r n) a b
    have eq : q = bit r := funext fun n => (h n).2
    subst q
    have f : follows s p r := fun n => (h n).1
    obtain ⟨x,hx,m⟩ := (k p (bit r) ip iq (by intro n; rw [ite_true]; exact f n)).mpr trivial
    refine ⟨p,x,ip,f,hx,m,?_⟩
    unfold outputOf
    have l := ip.graph
    apply pick_spec (p:=produces X s r)
    · exact ⟨_,by rw [l.fun_eq]; exact ⟨l,f,x,rfl,hx,m⟩⟩
    rintro _ ⟨g,eg,t,y,rfl,_,my⟩
    exact congrArg Real.v (sync ⟨g,eg⟩ ip t f my m (.inl rfl)).2
  obtain ⟨g,eg,_⟩ := formEmb (X:=reals M) (Y:=X) (outputDef X hs) (by
    intro z hz
    obtain ⟨_,_,_,_,l,_,eq⟩ := good z hz
    rw [eq]; exact l) (by
    intro z u hz hu eq
    obtain ⟨p,x,ip,f,_,m,e⟩ := good z hz
    obtain ⟨q,y,iq,t,_,l,e'⟩ := good u hu
    rw [e,e'] at eq
    have h := (sync ip iq f t m l (.inr (Real.ext eq))).1
    have he : ∀ a, M.mem a (reals M) → (view M a).v = a :=
      fun _ h' => congrArg Real.v (view_eq (M:=M) ⟨_,(M.power_spec _ _).mp h'⟩)
    exact (he z hz).symm.trans ((congrArg Real.v h).trans (he u hu)))
  exact ⟨g,eg⟩
end IU633FO.PerfectGame
