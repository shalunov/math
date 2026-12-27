import IU8113Moving

open IU16410 IU823FO IU821FO IU8111 Classical
noncomputable section
namespace IU8113
universe u
variable {M : Model.{u}} {F I : M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000


open IU222FO (ix live row)
variable {A L T W X : M.obj} {n k : N M}

def paid (M : Model.{u}) (A L T X : M.obj) (n : N M) (r : Real M) (j : N M) :=
  live M A L T n j ∧ ∀ i, i < val M L j →
    bit r (ix M T j i) = bit (row M X j.v) i

theorem paidD {Γ : Type u} {G : Ctx M Γ} {a b : Γ → N M} {x : Γ → Real M}
    (v : Num G a) (r : RV G x) (u : Num G b) :
    D G (fun t => paid M A L T X (a t) (x t) (b t)) := by
  unfold paid live ix IU222FO.row
  jl
  exact r.up

theorem paid_open (M : Model.{u}) (A L T X : M.obj) (k : N M) :
    ∃ U : Real M, ∀ n r, stage U k n r ↔ ∃ j, paid M A L T X n r j := by
  obtain ⟨U,s⟩ := mark_set (M:=M)
    (fun _ w => ∃ j, paid M A L T X (lo w) (unword w) j) (by
      apply D.exN
      let v := (Num.norm (V.root M)).up.hi
      exact paidD v.lo (unwordD v) (Num.norm (V.last _)))
  refine ⟨U,fun n r => ⟨?_,?_⟩⟩
  · rintro ⟨w,l,h,t⟩
    obtain ⟨j,⟨p,q,d⟩,e⟩ := (s _ _).mp h
    refine ⟨j,⟨p,ll q l,fun i a => tll (d i a) l⟩,fun i a => ?_⟩
    exact (t.same (unword_cyl w) _ (d i a)).trans (e i a)
  · rintro ⟨j,h,e⟩
    refine ⟨Cyl r n,by rw [Cyl,lo_tab]; exact .inl rfl,(s _ _).mpr ⟨j,?_,?_⟩,own _ _⟩
    · rwa [Cyl,lo_tab]
    exact fun i a => (agreeCyl (unword_cyl (Cyl r n)) _ (h.2.2 i a)).symm.trans (e i a)

def stamp (M : Model.{u}) (W L g : M.obj) (k j : N M) (x y : Real M) (i : N M) :=
  if i < k then bit y i else if i < val M L j then bit (row M W j.v) i
  else bit x (ix M g j i)

theorem stampD {Γ : Type u} {G : Ctx M Γ} {j : Γ → N M} {x y : Γ → Real M}
    {g : M.obj} (u : Num G j) (v : RV G x) (w : RV G y) :
    FnV G (fun t => stamp M W L g k (j t) (x t) (y t)) := by
  unfold FnV stamp IU222FO.row ix
  jl
  · exact w.up
  · exact v.up

theorem stamp_bit (M : Model.{u}) (W L g : M.obj) (k j : N M) (x y : Real M) (i : N M) :
    bit (tape (stamp M W L g k j x y)) i = stamp M W L g k j x y i := by
  have a : Inside (stamp M W L g k j x y) :=
    (stampD (G:=base M) (Num.const j) (RV.const x) (RV.const y)).internal M.empty
  rw [a.bit_tape]
  unfold stamp
  split <;> try split
  all_goals exact bit_bool _ _

theorem stamp_injective {g : M.obj} {x y z w : Real M} {j l : N M}
    (b : IU222FO.Budget M A L W k)
    (p : ∀ j, live M A L T n j →
      (∀ i, i < val M L j → ix M g j i = ix M T j i) ∧
        ∀ t, t<n → ∃ i, i<n ∧ ix M g j i=t)
    (d : paid M A L T X n x j) (e : paid M A L T X n z l)
    (h : Agree (tape (stamp M W L g k j x y)) (tape (stamp M W L g k l z w)) n) :
    Agree x z n ∧ Agree y w k := by
  have q (i) (hi : i<n) := h i hi
  simp only [stamp_bit,stamp] at q
  have same (i) (a : i < val M L j) (c : i < val M L l) :
      M.mem i.v (read M W j.v) ↔ M.mem i.v (read M W l.v) := by
    by_cases t : i<k
    · exact iff_of_false ((b.1 _ d.1.1).2 _ t) ((b.1 _ e.1.1).2 _ t)
    have v := q i (tll a d.1.2.1)
    rw [ite_eq_right t,ite_eq_right t,ite_eq_left a,ite_eq_left c] at v
    have ymem (u : N M) : bit (row M W u.v) i = 1 ↔ M.mem i.v (read M W u.v) := by
      rw [bit_one]
      have m : Inside (M:=M) (fun v => if M.mem v.v (read M W u.v) then 1 else 0) :=
        graph_exists (by fg)
      refine (m.spec.2 i).trans ?_
      dsimp only
      split
      next h' => exact iff_of_true (sn 0) h'
      next h' => exact iff_of_false (fun f => f rfl) h'
    rw [← ymem,← ymem,v]
  have jl' : j=l := by
    rcases total j l with (r|r)|r
    · exact r
    · obtain ⟨i,a,c,v⟩ := b.2 j l d.1.1 e.1.1 r
      exact (v (same i a c)).elim
    · obtain ⟨i,a,c,v⟩ := b.2 l j e.1.1 d.1.1 r
      exact (v (same i c a).symm).elim
  subst l
  have len := (b.1 _ d.1.1).1
  constructor
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := (p _ d.1).2 _ ht
    by_cases a : i<val M L j
    · rw [(p _ d.1).1 _ a,d.2 i a,e.2 i a]
    have c : ¬i<k := fun z => a (tll z len)
    simpa only [ite_eq_right c,ite_eq_right a] using q i hi
  · intro i hi
    simpa only [ite_eq_left hi] using q i (tll (tll hi len) d.1.2.1)

theorem paid_bound {U : Real M} (b : IU222FO.Budget M A L W k)
    (t : IU222FO.distinct M A L T)
    (s : ∀ n r, stage U k n r ↔ ∃ j, paid M A L T X n r j) : Bound U k := by
  intro n
  obtain ⟨g,p⟩ := IU222FO.shuffle_sites t n
  let pickJ := fun w => minim (paid M A L T X n (unword w))
  let f := fun v => Cyl (tape (stamp M W L g k (pickJ (lo v))
    (unword (lo v)) (unword (hi v)))) n
  have e : Inside f := by
    let v := Num.norm (V.root M)
    have q : Num (base M) (fun x => pickJ (lo (asN M x))) :=
      minD (P:=fun x => paid M A L T X n (unword (lo (asN M x))))
        (paidD (Num.const _) (unwordD v.up.lo) (Num.norm (V.last _)))
    exact graph_exists (cylD (stampD q (unwordD v.lo) (unwordD v.hi)).tape (Num.const _))
  have good (w) (h : Hit U k n w) :
      paid M A L T X n (unword w) (pickJ w) := by
    obtain ⟨x,rfl,l⟩ := h
    exact (min_spec (fun j => paidD (Num.const _) (RV.const _) j)
      ((s _ _).mp (stageL _ _ _ x _ (agreeCyl (unword_cyl _)) l))).1
  have c {w n : N M} (v : Level n w) : Cyl (unword w) n = w := by
    obtain ⟨x,rfl⟩ := v
    exact (cyl_eq (agreeCyl (unword_cyl _))).symm
  obtain ⟨u,r⟩ := e.repr
  refine ⟨u,?_⟩
  rw [← r]
  refine ⟨fun _ _ => ⟨_,rfl⟩,?_⟩
  rintro _ _ ⟨a,y,rfl,h,l⟩ ⟨d,z,rfl,h',l'⟩ eq
  simp only [f,lo_cp,hi_cp] at eq
  obtain ⟨x1,x2⟩ := stamp_injective b p (good a h) (good d h')
    (agreeCyl (eq.symm ▸ own _ _))
  rw [((c (hit_level h)).symm.trans ((cyl_eq x1).trans (c (hit_level h')))),((c l).symm.trans ((cyl_eq x2).trans (c l')))]

theorem fair_to_prefix {P : Real M → Prop} (h : Fair P) (k : N M) :
    ∃ U : Real M, Bound U k ∧ ∀ r : Real M, ¬ P r → OpenAt U k r := by
  obtain ⟨A,L,W,T,X,b,t,c⟩ := h k
  obtain ⟨U,e⟩ := paid_open M A L T X k
  refine ⟨U,paid_bound b t e,fun r hr => ?_⟩
  obtain ⟨j,s,q⟩ := c _ hr
  have y : Inside (ix M T j) := graph_exists (by unfold ix; fg)
  obtain ⟨m,v⟩ := finite_bound y (val M L j)
  let n := plus (val M L j) (S m)
  exact stage_open _ ((e n r).mpr ⟨j,⟨s,leP _ _,fun i a =>
    tll (ltS.mpr (v i a)) (leQ _ _)⟩,q⟩)

end IU8113
