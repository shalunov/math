import GroupTruth1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {V B F N W U i j C D : M.obj}

theorem join_one (cal : Calculus M X V F) (hc : M.mem C F) (hd : M.mem D F)
    (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
    ∃ E, M.mem E F ∧ ∀ x, M.mem x E ↔ M.mem x C ∧
      ∃ y, M.mem y D ∧ M.app x i = M.app y j := by
  obtain ⟨L,l⟩ := M.relate M.omega M.omega (push i (M.env j))
    (fun a => a 0 = a 2 ∧ a 1 = a 3) (by sets16410)
  change M.Rel M.omega M.omega L (fun a b => a = i ∧ b = j) at l
  obtain ⟨E,e,r⟩ := cal.join hc hd (L := L) l.1 (no_links M)
  refine ⟨E,e,fun x => (r x).trans (and_congr_right fun hx => ?_)⟩
  have mx := cal.semantics _ hc _ hx
  constructor
  · rintro ⟨y,hy,p,_⟩
    exact ⟨y,hy,p _ _ _ _ ((l.2 _ _ hi hj).mpr ⟨rfl,rfl⟩)
      (mx.2 _ hi).2 ((cal.semantics _ hd _ hy).2 _ hj).2⟩
  · rintro ⟨y,hy,eq⟩
    refine ⟨y,hy,?_,empty_match _ _ _⟩
    intro a b u v p s t
    obtain ⟨rfl,rfl⟩ := ((domain_rel l _ _).mp p).2.2
    exact (map_at mx s).symm.trans (eq.trans (map_at (cal.semantics _ hd _ hy) t))

variable (G : GroupCode M) {t d : M.obj}

theorem GroupWitness.inv_test (g : GroupWitness G d V B F N W U) (q c : Radius M) :
    Defines M F V (fun x => Controls G d (G.inverse (M.app x M.empty)) q c) := by
  have h := g.histories
  have cal := h.calculus
  have z := M.laws.infinity.1.1
  have o := M.laws.infinity.1.2 _ z
  have one : M.one ≠ M.empty := M.succ_ne _
  obtain ⟨I,hi,i⟩ := (h.language.lift G h.extendsAtoms).inv
  obtain ⟨C,hc,b⟩ := (g.controls q c).lift h.extendsAtoms
  obtain ⟨D,hd,p⟩ := join_one cal hi hc o z
  obtain ⟨E,he,r⟩ := join_one cal cal.top hd z z
  refine ⟨E,he,fun x => (r _).trans (and_congr_right fun hx => ?_)⟩
  have m := (cal.space _).mp hx
  constructor
  · rintro ⟨y,hy,a⟩
    obtain ⟨v,u,hu,e⟩ := (p _).mp hy
    have eq := ((i _).mp v).2
    change G.inverse (M.app y M.empty) = M.app y M.one at eq
    change M.app y M.one = M.app u M.empty at e
    change Controls G d (G.inverse (M.app x M.empty)) q c
    rw [a,eq,e]
    exact ((b _).mp hu).2
  · intro a
    have h1 := inverse_mem G (m.2 _ z).1
    obtain ⟨y,m1,k⟩ := change_one m h1 M.one
    obtain ⟨u,m2,l⟩ := change_one m h1 M.empty
    have e := (k _ z).2 (Ne.symm one)
    have f := (k _ o).1 rfl
    have u0 := (l _ z).1 rfl
    refine ⟨y,(p _).mpr ⟨(i _).mpr ⟨(cal.space _).mpr m1,?_⟩,u,
      (b _).mpr ⟨(cal.space _).mpr m2,?_⟩,f.trans u0.symm⟩,e.symm⟩
    · exact (congrArg G.inverse e).trans f.symm
    · change Controls G d (M.app u M.empty) q c
      rw [u0]
      exact a

theorem GroupWitness.both_moduli (g : GroupWitness G d V B F N W U) (a : LeftGauge G t d)
    {z : M.obj} (hz : M.mem z N) (q : Radius M) :
    ∃ b c : Radius M, Large M U (fun Y => Controls G d (M.app Y z) q b ∧
      Controls G d (G.inverse (M.app Y z)) q c) := by
  obtain ⟨b,h⟩ := g.modulus G a hz q
  obtain ⟨r,i,m,hi,l⟩ := (g.histories.labels _).mp hz
  obtain ⟨f,n⟩ := g.histories.labels.name m
  obtain ⟨c,v⟩ := conjugacy G a (inverse_mem G (m.2 _ hi).1) q
  refine ⟨b,c,h.both ?_ g.witness.ultra⟩
  rw [← (n.2 _ hi).unique l]
  exact (g.witness.test m n hi hi hi (P := fun x _ _ => Controls G d (G.inverse x) q c)
    (g.inv_test G q c)).mp v

end IU1796.History
