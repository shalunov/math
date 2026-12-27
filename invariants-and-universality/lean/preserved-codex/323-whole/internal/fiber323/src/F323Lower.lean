import F323Change
open IU16410 IU823FO Classical CE321
noncomputable section
namespace Fiber323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k : Γ → M.obj} {a b c x y z n w v e S U i t R B d₀ : M.obj}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


def cell (M : Model.{u}) (n w B : M.obj) :=
  cut M (IU323.C M) fun x => col M n w x = B

theorem cellAt : M.mem x (cell M n w B) ↔ M.mem x (IU323.C M) ∧ col M n w x = B :=
  mem_cut _ (p:=fun x => col M n w x = B) (by so) _

def Stable (M : Model.{u}) (n w R : M.obj) (P : M.obj → Prop) :=
  ∀ v, Valid M n v → shape M n v = shape M n w → Hits M n n w v R → P v

variable {o : Bool} {P : M.obj → Prop} {m : N M} {K : M.obj}

theorem vary (l : Level M o m.v a P) (p : Valid M m.v w) (s : Stable M m.v w K P)
    (k : Kernel (actual m w) K) (h : M.atPair K b B) (e : b ≠ B)
    {F : M.obj → M.obj} (d : V (base M) F)
    (c : ∀ x, M.mem x U → IU323.Small M (F x))
    (j : ∀ x y, M.mem x U → M.mem y U → F x = F y → x = y)
    (r : ∀ x y, M.mem x U → M.mem y U → Reserve M m.v w (un M (F x) (F y)))
    (atb : ∀ x, M.mem x U → ∀ z, M.mem z (F x) → col M m.v w z = b) :
    IU323.Emb M U a := by
  have u : M.mem B (shape M m.v w) := (k.toLink.at h).2
  have sb := ((mem_shape _ _ _).mp u).1
  refine IU323.emb (dr o (V.const m.v) (dchange m.v w B d)) ⟨?_,?_⟩
  · intro x hx
    have q : Reserve M m.v w (F x) :=
      reserveSub (r x x hx hx) fun _ f => (mem_un _ _ _).mpr (.inl f)
    apply (l _).mpr
    refine ⟨_,s _ (changeValid p B (c x hx) q) (shapeEq u q) ?_,rfl⟩
    intro z hz
    by_cases t : M.mem z (F x)
    · rw [colOn t sb,atb x hx z t]; exact h
    · rw [colOff t]; exact k.refl _ ((in_shape _ _).2.2.2 _ hz)
  intro x y hx hy eq
  exact j x y hx hy (changeInj p sb (r x y hx hy)
    (fun z hz => fun he => e ((atb x hx z hz).symm.trans he))
    (fun z hz => fun he => e ((atb y hy z hz).symm.trans he)) eq)

theorem bottom (l : Level M o m.v a P) (p : Valid M m.v w) (s : Stable M m.v w K P)
    (k : Kernel (actual m w) K) (h : M.atPair K M.empty B) (e : M.empty ≠ B) :
    IU323.Emb M (IU323.X M) a := by
  obtain ⟨r,hr,fresh⟩ := IU323.fresh (support (nsmall m) p.1).2
  have free (x z : M.obj) (t : M.mem z (IU323.pushSet M r x)) :
      col M m.v w z = M.empty := by
    obtain ⟨b,_,rfl⟩ := (IU323.memPush _).mp t
    exact by_contra fun ne => fresh b (occupied.mpr ne)
  apply vary l p s k h e (IU323.vpush (V.const r) (V.root M))
  · exact fun _ hx => IU323.pushed r (IU323.memX.mp hx).1.2
  · exact fun _ _ hx hy => IU323.push_inj hr (IU323.memX.mp hx).1 (IU323.memX.mp hy).1
  · intro x y _ _ z hz hn
    exact ⟨z,hz,fun t => hn (((mem_un _ _ _).mp t).elim (free x z) (free y z)),rfl⟩
  · exact fun x _ => free x

theorem switching (l : Level M o m.v a P) (p : Valid M m.v w) (s : Stable M m.v w K P)
    (k : Kernel (actual m w) K) (h : M.atPair K b B) (e : b ≠ B) (bn : b ≠ M.empty)
    (inf : ¬ Small M (cell M m.v w b)) : IU323.Emb M (IU323.C M) a := by
  have sub : M.sub (cell M m.v w b) (supp M m.v w) :=
    fun _ hx => occupied.mpr fun v => bn ((cellAt.mp hx).2.symm.trans v)
  have sm := (support (nsmall m) p.1).2.sub sub
  obtain ⟨f,hf,jf⟩ := IU323.stream sm (fun u => inf (finite u))
  let Z := cell M m.v w b
  have inc (z : M.obj) : M.sub (IU323.selected M Z f z) Z :=
    fun _ hx => (IU323.memSel.mp hx).1
  have odd (z : M.obj) (i : N M) :
      ¬ M.mem (read M f (IU823FO.S (ev i)).v) (IU323.selected M Z f z) := by
    intro hx
    obtain ⟨_,j,_,eq⟩ := IU323.memSel.mp hx
    have u := congrArg div2 (jf _ _ eq)
    rw [div_even,div_odd] at u
    exact nz (cp_inj u).2.symm
  have even (z : M.obj) (i : N M) :
      M.mem (read M f (ev i).v) (IU323.selected M Z f z) ↔ M.mem i.v z := by
    refine ⟨fun hx => ?_,fun t => IU323.memSel.mpr ⟨hf _,i,t,rfl⟩⟩
    obtain ⟨_,j,hj,eq⟩ := IU323.memSel.mp hx
    have u := congrArg div2 (jf _ _ eq)
    rw [div_even,div_even] at u
    exact (cp_inj u).1 ▸ hj
  apply vary l p s k h e (IU323.vsel Z f)
  · exact fun z _ => ⟨fun x hx => (cellAt.mp (inc z x hx)).1,sm.sub (inc z)⟩
  · intro z v hz hv eq; apply IU323.realExt hz hv; intro i
    rw [← even z i,eq,even]
  · intro z v _ _ x hx _
    by_cases t : col M m.v w x = b
    · have a₁ := cellAt.mp (hf (IU823FO.S (ev 0)))
      exact ⟨_,(M.power_spec _ _).mp a₁.1,fun j => ((mem_un _ _ _).mp j).elim
        (odd z 0) (odd v 0),a₁.2.trans t.symm⟩
    · exact ⟨x,hx,fun j => t (cellAt.mp (((mem_un _ _ _).mp j).elim (inc z x) (inc v x))).2,rfl⟩
  · exact fun z _ x hx => (cellAt.mp (inc z x hx)).2

end Fiber323
