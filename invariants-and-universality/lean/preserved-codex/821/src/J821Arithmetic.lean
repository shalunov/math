import J821Names
open IU16410 IU823FO
noncomputable section
namespace IU821FO.Uniform
universe u
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {p q : ∀ M : Model.{u}, E M → Prop}
variable {f g : ∀ M : Model.{u}, E M → M.obj}
variable {i j : ∀ M : Model.{u}, E M → N M}
variable {x y : ∀ M : Model.{u}, E M → Real M}

theorem U.allN {r : ∀ M : Model.{u}, E M → N M → Prop}
    (d : U fun M s => r M (tail s) (asN M (s 0))) : U fun M s => ∀ a, r M s a :=
  (U.all (r:=fun M s x => r M s (asN M x)) d).change fun _ _ =>
    ⟨fun h n => by simpa only [asN_v] using h n.v,fun h _ => h _⟩
theorem U.exN {r : ∀ M : Model.{u}, E M → N M → Prop}
    (d : U fun M s => r M (tail s) (asN M (s 0))) : U fun M s => ∃ a, r M s a :=
  (U.ex (r:=fun M s x => r M s (asN M x)) d).change fun _ _ =>
    ⟨fun ⟨_,h⟩ => ⟨_,h⟩,fun ⟨n,h⟩ => ⟨n.v,by rwa [asN_v]⟩⟩
theorem U.allR {r : ∀ M : Model.{u}, E M → Real M → Prop}
    (d : U fun M s => r M (tail s) (view M (s 0))) : U fun M s => ∀ a, r M s a :=
  (U.all (r:=fun M s x => r M s (view M x)) d).change fun _ _ =>
    ⟨fun h n => by simpa only [view_eq] using h n.v,fun h _ => h _⟩
theorem U.exR {r : ∀ M : Model.{u}, E M → Real M → Prop}
    (d : U fun M s => r M (tail s) (view M (s 0))) : U fun M s => ∃ a, r M s a :=
  (U.ex (r:=fun M s x => r M s (view M x)) d).change fun _ _ =>
    ⟨fun ⟨_,h⟩ => ⟨_,h⟩,fun ⟨n,h⟩ => ⟨n.v,by rwa [view_eq]⟩⟩

theorem B.pick {r : ∀ M : Model.{u}, E M → N M → Prop}
    (d : U fun M s => r M (tail s) (asN M (s 0))) :
    B fun M s => IU823FO.pick 0 (r M s) := by
  have v := T.pick (r:=fun M s z => M.mem z M.omega ∧ r M s (asN M z))
    T.empty (((T.at 0).mem T.omega).and d)
  apply U.change v
  intro M s
  let P := r M (tail s)
  have e : (IU823FO.pick (0 : N M) P).v =
      IU823FO.pick M.empty (fun x => M.mem x M.omega ∧ P (asN M x)) := by
    rw [pick_iff]
    rcases (pick_iff (0 : N M) P _).mp rfl with ⟨h,t⟩|⟨h,t⟩
    · refine .inl ⟨⟨N.ok _,by rwa [asN_v]⟩,fun z hz => ?_⟩
      let n : N M := ⟨z,hz.1⟩
      have q : P n := by rw [← asN_v n]; exact hz.2
      exact congrArg N.v (t n q)
    · refine .inr ⟨congrArg N.v h,?_⟩
      rintro ⟨x,⟨hx,hp⟩,he⟩
      let n : N M := ⟨x,hx⟩
      refine t ⟨n,by rw [← asN_v n]; exact hp,fun z hz => N.ext ?_⟩
      exact he _ ⟨z.ok,by rwa [asN_v]⟩
  exact iff_of_eq (congrArg (fun z => s 0 = z) e.symm)

theorem B.rename (d : B i) (r : Nat → Nat) : B fun M s => i M (fun n => s (r n)) :=
  U.rename d.v (top r)

variable {step : ∀ M : Model.{u}, E M → N M → N M → N M}
theorem U.trace (hb : B i) (hn : B j) (hf : T f)
    (d : B fun M s => step M (tail (tail s)) (asN M (s 1)) (asN M (s 0))) :
    U fun M s => Trace (i M s) (step M s) (j M s) (f M s) := by
  have t : U fun M s => val M (f M s) 0 = i M s ∧ ∀ a b : N M, a < j M s →
      val M (f M s) a = b → val M (f M s) (S a) = step M s a b := by
    apply U.and ((B.val hf B.zero).eq hb)
    apply U.allN; apply U.allN
    let a := B.norm (T.at.{u} 1)
    exact (a.lt hn.up.up).imp (((B.val hf.up.up a).eq (B.norm (T.at 0))).imp
      ((B.val hf.up.up a.s).eq d))
  exact t.change fun _ _ => ⟨fun h => ⟨h.1,fun a e => h.2 a _ e rfl⟩,
    fun h => ⟨h.1,by rintro a b e rfl; exact h.2 _ e⟩⟩
theorem B.iter (hb : B i) (hn : B j)
    (d : B fun M s => step M (tail (tail s)) (asN M (s 1)) (asN M (s 0))) :
    B fun M s => IU823FO.iter (i M s) (step M s) (j M s) := by
  apply B.pick
  apply U.ex
  apply U.and
  · exact U.trace (step:=fun M s => step M (tail (tail s))) hb.up.up hn.up.up
      (T.at 0) (d.rename (top (top (fun n => n+2))))
  exact (B.val (T.at 0) hn.up.up).eq (B.norm (T.at 1))

theorem B.plus (a : B i) (b : B j) : B fun M s => IU823FO.plus (i M s) (j M s) :=
  B.iter (step:=fun _ _ _ x => S x) a b (B.norm (T.at 0)).s
theorem B.pred (a : B i) : B fun M s => IU823FO.pred (i M s) :=
  B.iter (step:=fun _ _ x _ => x) B.zero a (B.norm (T.at 1))
theorem B.tri (a : B i) : B fun M s => IU823FO.tri (i M s) :=
  B.iter (step:=fun _ _ m n => IU823FO.plus n (S m)) B.zero a
    ((B.norm (T.at 0)).plus (B.norm (T.at 1)).s)
theorem B.cp (a : B i) (b : B j) : B fun M s => IU823FO.cp (i M s) (j M s) :=
  (a.plus b).tri.plus b
theorem B.lo (a : B i) : B fun M s => IU823FO.lo (i M s) :=
  B.pick (r:=fun M s x => ∃ b, IU823FO.cp x b = i M s) (by
    apply U.exN
    exact ((B.norm (T.at 1)).cp (B.norm (T.at 0))).eq a.up.up)
theorem B.hi (a : B i) : B fun M s => IU823FO.hi (i M s) :=
  B.pick (r:=fun M s x => ∃ b, IU823FO.cp b x = i M s) (by
    apply U.exN
    exact ((B.norm (T.at 0)).cp (B.norm (T.at 1))).eq a.up.up)
theorem B.bit (a : R x) (b : B i) : B fun M s => IU823FO.bit (x M s) (i M s) := by
  apply U.change (T.ite (b.v.mem a.v) B.one.v B.zero.v)
  intro M s; by_cases h : M.mem (i M (tail s)).v (x M (tail s)).v <;> simp [IU823FO.bit,h]
theorem B.bool (a : B i) : B fun M s => IU823FO.bool (i M s) := by
  apply U.change (T.ite (a.eq B.zero) B.zero.v B.one.v)
  intro M s; by_cases h : i M (tail s) = 0 <;> simp [IU823FO.bool,h]
theorem B.look (a : B i) (b : B j) : B fun M s => IU823FO.look (i M s) (j M s) :=
  (B.iter (step:=fun _ _ _ z => IU823FO.hi z) a.hi
    (B.iter (step:=fun _ _ _ z => IU823FO.pred z) a.lo.pred b (B.norm (T.at 0)).pred)
    (B.norm (T.at 0)).hi).lo
theorem B.cyl (a : R x) (b : B i) : B fun M s => Cyl (x M s) (i M s) :=
  b.cp (B.iter (step:=fun M s n w => IU823FO.cp (IU823FO.bit (x M s) n) w) B.zero b
    ((B.bit a.up.up (B.norm (T.at 1))).cp (B.norm (T.at 0))))
end IU821FO.Uniform
