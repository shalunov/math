import IU8113Density

open IU16410 IU823FO IU821FO IU8111 Classical
noncomputable section
namespace IU8113
universe u
variable {M : Model.{u}} {F I : M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000


variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x : Γ → Real M}

theorem thinD {P : Γ → Real M → Prop}
    (d : D A.up (fun a => P a.1 (view M a.2))) (v : Num A i) :
    D A (fun a => Thin (P a) (i a)) := by
  apply D.exR
  let r := RV.view (V.last A)
  apply D.and (boundD r v.up)
  apply D.allR
  apply D.imp _ (openD r.up v.up.up (RV.view (V.last _)))
  apply D.pull (B:=A.up.up) (r:=fun a => (a.1.1,a.2)) d
  intro t h
  rcases h with rfl|⟨z,l,rfl⟩
  · exact .inl rfl
  exact .inr ⟨_,.inr ⟨z,l,rfl⟩,rfl⟩

theorem shieldD (a : Num A i) (b : Num A j) (c : Num A k) (w : RV A x) :
    D A (fun z => Shield (i z) (j z) (k z) (x z)) := by
  apply D.allR
  let E := RV.view (V.last A)
  apply D.imp (capD E c.up (Num.const 1))
  apply thinD (P:=fun t y => OpenAt (x t.1) 0 y ∧ Pull (i t.1) (view M t.2) y) _ b.up
  let r := RV.view (V.last A.up)
  exact (openD w.up.up (Num.const _) r).and (pullD a.up.up E.up r)

def Store (j m : N M) (W : Real M) :=
  Outside (lo j) (S (S j)) W ∧ Shield (lo j) (S (S j)) (S m) W

theorem storeD (a : Num A i) (b : Num A j) (w : RV A x) :
    D A (fun z => Store (i z) (j z) (x z)) :=
  (outsideD a.lo a.s.s w).and (shieldD a.lo a.s.s b.s w)

theorem stores (ad : AD M) :
    ∃ m : Fn M, Inside m ∧ ∃ G, ∀ j, Store j (m j) (entry M G j) := by
  let P := fun j m : N M => ∃ W, Store j m W
  have d : SeqDef M P := by
    intro Γ A i j a b
    apply D.exR
    exact storeD a.up b.up (RV.view (V.last _))
  have e (j) : ∃ m, P j m := by
    obtain ⟨m,s,W,w,o⟩ := stable_cost (lo j) (S (S (S (S j)))) (S (S j))
    refine ⟨m,W,?_,shield_of_optimal ad w o⟩
    obtain ⟨V,r,v⟩ := o.1
    obtain ⟨E,p⟩ := mark_set (fun _ => Mark V m)
      (markD (RV.const _) (Num.const _) (Num.norm (IU823FO.V.root M)).hi)
    refine ⟨E,(bound_iff _ _).mpr ?_,fun y g => ?_⟩
    · intro n
      have t : charge E (S (S j)) n = charge V m n := by
        unfold charge; apply congrArg count; funext u; simp only [Hit,p]
      rw [t]
      obtain ⟨a,rfl⟩ := apart s
      have z := (bound_iff _ _).mp r n
      rw [stretch_assoc] at z
      exact ll (le_stretch _ _) z
    obtain ⟨x,t,q⟩ := v y g
    exact ⟨x,t,by simpa only [OpenAt,p] using q⟩
  let m := fun j => minim (P j)
  have r : Inside m := graph_exists (minD (P:=fun v => P (asN M v))
    (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  exact ⟨m,r,real_choice (P:=fun j => Store j (m j)) ad
    (fun a b => storeD a ((FnV.fixed r).call a) b)
    (fun j => (min_spec (SeqDef.row d j) (e j)).1)⟩

def Reject (M : Model.{u}) (G : M.obj) (j : N M) (x : Real M) :=
  ∃ y, IU882.Gives y x (lo j) ∧ ¬OpenAt (entry M G j) 0 y

theorem rejects {m : Fn M} {G : M.obj} (ad : AD M)
    (s : ∀ j, Store j (m j) (entry M G j)) :
    ∃ U : Real M, Cap U 1 1 ∧ ∀ j x, Reject M G j x → OpenAt U 0 x := by
  have d : ChoiceDef M (Reject M G) := by
    intro Γ A i x a b
    apply D.exR
    let u := RV.view (V.last A)
    exact (IU882.dGives u b.up a.up.lo).and
      (openD (entryD (V.const G) a.up) (Num.const _) u).neg
  have t (j) : Thin (Reject M G j) (plus 1 (S j)) := by
    rw [show (1:N M) = S 0 from rfl,sp,zp]
    obtain ⟨E,e,v⟩ := (s j).1
    refine ⟨E,e,?_⟩
    rintro x ⟨y,g,r⟩
    obtain ⟨z,h,p⟩ := v _ r
    rwa [IU882.gives_unique g h]
  obtain ⟨E,e,v⟩ := thin_sum ad d t
  obtain ⟨U,u,f⟩ := prefix_cap e
  exact ⟨U,u,fun j x p => (f x).mpr (v _ ⟨j,p⟩)⟩

def PullTable (M : Model.{u}) (G H : M.obj) (m : Fn M) :=
  ∀ j w, Cap (entry M H (cp j w)) (S (S j)) 1 ∧
    (Cap (finiteOpen w) (S (m j)) 1 →
      ∀ y, OpenAt (entry M G j) 0 y → Pull (lo j) (finiteOpen w) y →
        OpenAt (entry M H (cp j w)) 0 y)

theorem pull_table {m : Fn M} {G : M.obj} (ad : AD M) (hm : Inside m)
    (s : ∀ j, Store j (m j) (entry M G j)) :
    ∃ H, PullTable M G H m := by
  let R := fun j w (U : Real M) => Cap U (S (S j)) 1 ∧
    (Cap (finiteOpen w) (S (m j)) 1 → ∀ y, OpenAt (entry M G j) 0 y →
      Pull (lo j) (finiteOpen w) y → OpenAt U 0 y)
  have d : ChoiceDef M (fun i => R (lo i) (hi i)) := by
    intro Γ A i x a b
    apply D.and (capD b a.lo.s.s (Num.const _))
    apply D.imp (capD (finiteOpenD a.hi) ((FnV.fixed hm).call a.lo).s (Num.const _))
    apply D.allR
    let r := RV.view (V.last A)
    exact (openD (entryD (V.const G) a.up.lo) (Num.const _) r).imp
      ((pullD a.up.lo.lo (finiteOpenD a.up.hi) r).imp (openD b.up (Num.const _) r))
  have h (j w) : ∃ U, R j w U := by
    by_cases c : Cap (finiteOpen w) (S (m j)) 1
    · obtain ⟨E,e,v⟩ := (s j).2 _ c
      obtain ⟨U,u,f⟩ := prefix_cap e
      exact ⟨U,u,fun _ y a p => (f _).mpr (v y ⟨a,p⟩)⟩
    obtain ⟨U,u,_⟩ := prefix_cap (empty_bound (S (S j)))
    exact ⟨U,u,fun v => (c v).elim⟩
  obtain ⟨H,e⟩ := real_choice ad d (fun _ => h _ _)
  refine ⟨H,fun j w => ?_⟩
  have a := e (cp j w)
  simp only [lo_cp,hi_cp] at a
  exact a

end IU8113
