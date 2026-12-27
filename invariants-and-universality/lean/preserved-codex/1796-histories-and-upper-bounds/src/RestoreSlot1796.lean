import DeleteSlot1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {S T z A w f g r q N F V C D x y i : M.obj}

theorem Good.drop (a : Good M V S w f r C) (del : Removed M S z T)
    (absent : ¬∃ j, M.atPair f j z) : Good M V T w f r C := by
  have lift (j t) (p : Spot M S w f j t) : Spot M T w f j t := by
    obtain ⟨u,hu,d,e⟩ := p
    exact ⟨u,(del _).mpr ⟨hu,fun eq => absent ⟨t,eq ▸ d⟩⟩,d,e⟩
  exact ⟨fun _ hx b => a.1 _ hx (fun j t _ _ p => b _ _ _ _ (lift j t p)),
    fun _ _ hx hy b => a.2 _ _ hx hy (fun j t _ _ p => b _ _ _ _ (lift j t p))⟩

theorem Good.project (a : Good M V S w f r C) (del : Removed M S z T)
    (s : M.sub S A) (hz : M.mem z S) (mw : M.Map w A M.omega) (inj : M.InjOn w A)
    (mr : M.Map r M.K X) (nf : Naming M F N r f) (hi : M.mem i M.K) (e : M.app f i = z)
    (cal : Calculus M X V F) (hc : M.mem C F)
    (d : ∀ x, M.mem x D ↔ M.mem x V ∧ ∃ y, M.mem y C ∧ Same M T w f x y) :
    Good M V T w f r D := by
  constructor
  · intro x hx b
    obtain ⟨u,m,v,l⟩ := del.fill s hz mw inj mr nf hi e ((cal.space _).mp hx) b
    exact (d _).mpr ⟨hx,u,a.1 _ ((cal.space _).mpr m) v,l⟩
  · intro x y hx hy b
    obtain ⟨h,u,hu,l⟩ := (d _).mp hx
    have mx := (cal.space _).mp h
    have my' := (cal.space _).mp hy
    have mu := cal.semantics _ hc _ hu
    exact (d _).mpr ⟨hy,u,hu,(same_iff my' mu mw T f).mpr (fun j t p =>
      ((same_iff mx my' mw T f).mp b j t p).symm.trans ((same_iff mx mu mw T f).mp l j t p))⟩

theorem Removed.restore (del : Removed M S z T)
    (s : M.sub S A) (hz : M.mem z S) (mw : M.Map w A M.omega) (inj : M.InjOn w A)
    (mx : M.Map x M.omega X) (my' : M.Map y M.omega X) (l : Same M T w f x y) :
    ∃ u, M.Map u M.omega X ∧ Same M S w f y u ∧ ∀ g, Same M T w g x u := by
  obtain ⟨u,m,d⟩ := change_one mx (my'.2 _ (mw.2 _ (s _ hz)).1).1 (M.app w z)
  have all (g) : Same M T w g x u := by
    apply (same_iff mx m mw T g).mpr
    rintro j t ⟨a,ha,b,c⟩
    have sp : Spot M T w g j t := ⟨a,ha,b,c⟩
    exact ((d _ (pair_domain mw c).2).2 (del.omit s hz mw inj sp)).symm
  refine ⟨u,m,(same_iff my' m mw S f).mpr ?_,all⟩
  rintro j t ⟨a,ha,p,q⟩
  by_cases k : a = z
  · subst a
    have h := (map_at mw q).symm
    rw [(d _ (pair_domain mw q).2).1 h,h]
  · have sp : Spot M T w f j t := ⟨_,(del _).mpr ⟨ha,k⟩,p,q⟩
    exact ((same_iff mx my' mw T f).mp l _ _ sp).symm.trans
      ((same_iff mx m mw T f).mp (all f) _ _ sp)

theorem Good.meet (a : Good M V S w f r C) (b : Good M V S w f r D)
    {U : M.obj} (u : ∀ x, M.mem x U ↔ M.mem x C ∧ M.mem x D) :
    Good M V S w f r U :=
  ⟨fun _ hx p => (u _).mpr ⟨a.1 _ hx p,b.1 _ hx p⟩,
    fun _ _ hx hy p => (u _).mpr ⟨a.2 _ _ ((u _).mp hx).1 hy p,b.2 _ _ ((u _).mp hx).2 hy p⟩⟩

theorem merge_conditions (cal : Calculus M X V F) {B : M.obj} (fin : FiniteSet M B)
    (sub : M.sub B F) (all : ∀ C, M.mem C B → Good M V S w f r C) :
    ∃ U, M.mem U F ∧ Good M V S w f r U ∧ ∀ C, M.mem C B → M.sub U C := by
  obtain ⟨A,h⟩ := M.cut F (push V (push S (push w (push f (M.env r)))))
    (fun s => Good M (s 1) (s 2) (s 3) (s 4) (s 5) (s 0))
    (by unfold Good Fits Same Spot; sets16410)
  change ∀ C, M.mem C A ↔ M.mem C F ∧ Good M V S w f r C at h
  obtain ⟨R,l⟩ := M.relate B A (M.env A) (fun s => M.sub (s 1) (s 0)) (by sets16410)
  change M.Rel B A R (fun C U => M.sub U C) at l
  have v : M.mem V A := (h _).mpr ⟨cal.top,fun _ a _ => a,fun _ _ _ a _ => a⟩
  obtain ⟨U,u,c⟩ := finite_tests fin l ⟨V,v⟩ (by
    intro D E hd he
    obtain ⟨e,b⟩ := (h _).mp he
    obtain ⟨Z,z,t⟩ := cal.meet (sub _ hd) e
    exact ⟨Z,(h _).mpr ⟨z,(all _ hd).meet b t⟩,fun _ j => ((t _).mp j).1,
      fun _ _ a _ j => a _ ((t _).mp j).2⟩)
  exact ⟨U,((h _).mp u).1,((h _).mp u).2,c⟩

end IU1796.History
