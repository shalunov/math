import IU13BNativeRule5UniformSlots
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5.Frame.Uniform
open Scope
variable {V : ZFCModel.{0}} {P Raw k X F Nm Var Global : V.obj}

variable {Par Stamp q K PowerP Child Masks EncName namedδ δ : V.obj}

theorem finish_many (R : Family V P Raw k X F Nm Var Global)
    {T : V.obj → V.obj → Prop} {D : V.obj → Prop}
    (a : Uniformly V Raw k X F Nm T D)
    (d : ∀ j, V.mem j V.omega → D j → V.mem j q) :
    ∃ p, ∀ U S, V.atPair X U S → Compiled V Raw U S F Nm q p (T U) := by
  obtain ⟨e,z⟩ := blank R.sy R.ident
  obtain ⟨b,m,i,p,_,_,im,r⟩ := a _ _ z
  refine ⟨packet V b k i Nm,fun U S us => ?_⟩
  obtain ⟨t,f⟩ := r b m p (fun _ _ _ _ => Iff.rfl) U S us
  exact ⟨⟨_,root R.sy R.ident p (V.omega_ord.1 _ p.1 _ im),rfl,
    fun j jw h => d _ jw (f j jw h)⟩,t⟩

theorem frame_many (R : Family V P Raw k X F Nm Var Global)
    (vars : Variables V Var Nm Global)
    (tr : ∀ U S, V.atPair X U S → V.isTrans U)
    (qw : V.mem q V.omega)
    (d : Available V X Var Nm Global δ) (t : Constant V Var Nm Global K) :
    ∃ p b i, ∀ U S, V.atPair X U S →
      Compiled V Raw U S F Nm q p
        (fun _ => sharpClassSat V.mem (fun y => V.mem y U) (V.env δ) nativeLargestFormula) ∧
      Compiled V Raw U S F Nm q b
        (fun g => Below V U δ ∧ Below V U K ∧ ∀ j, V.mem j q → Below V U (V.app g j)) ∧
      Compiled V Raw U S F Nm q i (fun _ => RankInaccessibleAt V U δ) := by
  have largest := many_constant_formula R vars nativeLargestFormula d.2
  have inside := many_inside R vars qw d.2 t
  obtain ⟨φ,hφ⟩ := native_rank_inaccessible_code 0
  have inacc := many_constant_formula R vars φ d.2
  have close : ∀ j, V.mem j V.omega → False → V.mem j q := fun _ _ h => h.elim
  obtain ⟨p,pp⟩ := finish_many R largest close
  obtain ⟨b,pb⟩ := finish_many R inside (fun _ _ h => h)
  obtain ⟨a,pa⟩ := finish_many R inacc close
  refine ⟨p,b,a,fun U S us => ⟨pp _ _ us,pb _ _ us,(pa _ _ us).1,fun g gm => ?_⟩⟩
  exact ((pa _ _ us).2 g gm).trans (hφ V U (tr _ _ us) (V.env δ) (fun _ => d.1 _ _ us))

structure Stock (V : ZFCModel.{0}) (X Var Nm Global Par Stamp q K PowerP Child Masks EncName namedδ δ : V.obj) : Prop where
  om : Available V X Var Nm Global V.omega
  ze : Available V X Var Nm Global V.empty
  on : Available V X Var Nm Global V.one
  par : Available V X Var Nm Global Par
  vr : Available V X Var Nm Global Var
  st : Available V X Var Nm Global Stamp
  qq : Available V X Var Nm Global q
  kk : Available V X Var Nm Global K
  pw : Available V X Var Nm Global PowerP
  ch : Available V X Var Nm Global Child
  ma : Available V X Var Nm Global Masks
  en : Available V X Var Nm Global EncName
  nd : Available V X Var Nm Global namedδ
  dd : Available V X Var Nm Global δ
  indices : ∀ i, V.mem i q → Available V X Var Nm Global i

theorem many_bound_move
    (R : Family V P Raw k X F Nm Var Global) (vars : Variables V Var Nm Global)
    (tr : ∀ U S, V.atPair X U S → V.isTrans U) (names : Stock V X Var Nm Global Par Stamp q K PowerP Child Masks EncName namedδ δ) :
    Uniformly V Raw k X F Nm
      (fun U g => BoundMove V U V.omega V.empty V.one Par Var Stamp (V.app g V.empty) q K PowerP Child Masks EncName namedδ δ)
      (fun j => V.mem j V.one) := by
  let pos : Nat → Slot V
    | 0 => .name V.omega
    | 1 => .name V.empty
    | 2 => .name V.one
    | 3 => .name Par
    | 4 => .name Var
    | 5 => .name Stamp
    | 6 => .bound V.empty
    | 7 => .name q
    | 8 => .name K
    | 9 => .name PowerP
    | 10 => .name Child
    | 11 => .name Masks
    | 12 => .name EncName
    | 13 => .name namedδ
    | _ => .name δ
  have good : ∀ n, (pos n).ok Var Nm Global V.one := by
    rintro (_|_|_|_|_|_|_|_|_|_|_|_|_|_|n)
    · exact names.om.2
    · exact names.ze.2
    · exact names.on.2
    · exact names.par.2
    · exact names.vr.2
    · exact names.st.2
    · exact at_top V V.empty
    · exact names.qq.2
    · exact names.kk.2
    · exact names.pw.2
    · exact names.ch.2
    · exact names.ma.2
    · exact names.en.2
    · exact names.nd.2
    · exact names.dd.2
  obtain ⟨φ,read⟩ := BoundMove_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14
  apply (many_formula R vars φ (V.laws.infinity.1.2 _ V.laws.infinity.1.1) pos good).change _ (fun _ _ h => h)
  intro U S us g gm
  exact read V U (tr _ _ us) (fun n => (pos n).read g) (by
    rintro (_|_|_|_|_|_|_|_|_|_|_|_|_|_|n)
    · exact names.om.1 _ _ us
    · exact names.ze.1 _ _ us
    · exact names.on.1 _ _ us
    · exact names.par.1 _ _ us
    · exact names.vr.1 _ _ us
    · exact names.st.1 _ _ us
    · exact (gm.2 _ V.laws.infinity.1.1).1
    · exact names.qq.1 _ _ us
    · exact names.kk.1 _ _ us
    · exact names.pw.1 _ _ us
    · exact names.ch.1 _ _ us
    · exact names.ma.1 _ _ us
    · exact names.en.1 _ _ us
    · exact names.nd.1 _ _ us
    · exact names.dd.1 _ _ us)

theorem stretch_many
    (R : Family V P Raw k X F Nm Var Global) (vars : Variables V Var Nm Global)
    (tr : ∀ U S, V.atPair X U S → V.isTrans U) (qw : V.mem q V.omega)
    (names : Stock V X Var Nm Global Par Stamp q K PowerP Child Masks EncName namedδ δ) :
    ∃ p, ∀ U S, V.atPair X U S → Compiled V Raw U S F Nm q p (OriginalStretch V U Par Var Stamp q K PowerP Child Masks EncName namedδ δ) := by
  have keep := many_retained_prefix R vars tr names.st names.ze names.on qw names.indices
  have body := many_bound_move R vars tr names
  have whole := many_and R keep body
  have deny := forAll R (A := fun j => V.mem j q) (many_not R whole)
    (fun U h t => ¬ ((∀ i, V.mem i q → Retained V U Stamp V.empty V.one t i (V.app h i)) ∧
      BoundMove V U V.omega V.empty V.one Par Var Stamp t q K PowerP Child Masks EncName namedδ δ)) (by
        intro U S us h hm t tu g gm sh
        apply not_congr
        rw [map_at gm sh.1]
        exact and_congr (forall_congr' fun i => imp_congr_right fun iq => by
          rw [map_at gm (sh.2 _ (V.omega_ord.1 _ qw _ iq))]) Iff.rfl) (by
        intro j jw edge
        rcases edge with a|b
        · exact pred_lt qw a
        · have u := pred_lt V.laws.infinity.1.1 b
          exact (V.laws.empty_spec _ u).elim)
  apply finish_many R (D := fun j => V.mem j q) _ (fun _ _ h => h)
  apply (many_not R deny).change _ (fun _ _ h => h)
  intro U S us h hm
  exact ⟨fun w => Classical.byContradiction (fun n => w (fun t tu p => n ⟨t,tu,p⟩)),
    fun ⟨t,tu,p⟩ w => w t tu p⟩


end IU13B1.RankClock.Rule5.Frame.Uniform
