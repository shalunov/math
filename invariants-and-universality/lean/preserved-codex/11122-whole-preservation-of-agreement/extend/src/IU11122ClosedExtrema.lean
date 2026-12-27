import IU11122CodedCutPaths

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

def LeftEdge (V : ZFCModel.{0}) (T x a : V.obj) :=
  V.mem a T ∧ V.sub a x ∧ ∀ t, V.mem t T → V.sub t x → V.sub t a

def RightEdge (V : ZFCModel.{0}) (T x a : V.obj) :=
  V.mem a T ∧ V.sub x a ∧ ∀ t, V.mem t T → V.sub x t → V.sub a t

theorem left_edge (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (op : OpenOnLine V S w) (dif : Diff V.toSets S w T)
    (mx : V.mem x S) (mt : V.mem t T) (le : V.sub t x) : ∃ a, LeftEdge V T x a := by
  have cx := (hs _).mp mx
  have cuts := fun z h => (hs z).mp ((dif z).mp h).1
  obtain ⟨a,ha⟩ := V.cut x (push T (V.env x))
    (fun s => ∃ u, V.mem u (s 1) ∧ V.sub u (s 2) ∧ V.mem (s 0) u)
    (by repeat' first | apply D.sub | apply D.some | apply D.both | apply D.atom)
  have rule (q) : V.mem q a ↔ V.mem q x ∧ ∃ u, V.mem u T ∧ V.sub u x ∧ V.mem q u := ha q
  have ax : V.sub a x := fun _ m => ((rule _).mp m).1
  have upper (u) (mu : V.mem u T) (su : V.sub u x) : V.sub u a :=
    fun _ m => (rule _).mpr ⟨su _ m,u,mu,su,m⟩
  obtain ⟨p,hit⟩ := (cuts t mt).1
  obtain ⟨q,sq,n⟩ := cx.2.1
  have ca : SignedCut V a := by
    refine ⟨⟨_,upper t mt le _ hit⟩,⟨_,sq,fun m => n (ax _ m)⟩,?_,?_⟩
    · intro i mi
      obtain ⟨_,u,mu,su,m⟩ := (rule i).mp mi
      obtain ⟨si,j,mj,lt⟩ := (cuts _ mu).2.2.1 i m
      exact ⟨si,j,upper _ mu su _ mj,lt⟩
    intro i j si mj lt
    obtain ⟨_,u,mu,su,m⟩ := (rule j).mp mj
    exact upper _ mu su _ ((cuts _ mu).2.2.2 i j si m lt)
  have sa := (hs _).mpr ca
  refine ⟨a,(dif _).mpr ⟨sa,?_⟩,ax,upper⟩
  intro bad
  obtain ⟨l,r,_,⟨ml,s,sr,no⟩,all⟩ := op _ sa bad
  obtain ⟨_,u,mu,su,m⟩ := (rule l).mp ml
  exact ((dif u).mp mu).2 (all u ((dif _).mp mu).1 ⟨m,s,sr,fun h => no (upper _ mu su _ h)⟩)

theorem right_edge (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (op : OpenOnLine V S w) (dif : Diff V.toSets S w T)
    (mx : V.mem x S) (mt : V.mem t T) (le : V.sub x t) : ∃ a, RightEdge V T x a := by
  have cx := (hs _).mp mx
  have cuts := fun z h => (hs z).mp ((dif z).mp h).1
  obtain ⟨a,ha⟩ := V.cut t (push T (V.env x))
    (fun s => ∃ r, LessQ V (s 0) r ∧ ∀ u, V.mem u (s 1) → V.sub (s 2) u → V.mem r u)
    (by repeat' first | apply dLessQ | apply D.sub | apply D.some | apply D.both | apply D.atom | apply D.imp | apply D.every)
  have rule (q) : V.mem q a ↔ ∃ r, LessQ V q r ∧ ∀ u, V.mem u T → V.sub x u → V.mem r u :=
    (ha q).trans (and_iff_right_of_imp fun ⟨_,lt,all⟩ => cut_below (cuts _ mt) lt (all t mt le))
  have xa : V.sub x a := by
    intro i mi
    obtain ⟨r,mr,lt⟩ := cut_round cx mi
    exact (rule _).mpr ⟨_,lt,fun _ _ su => su _ mr⟩
  have lower (u) (mu : V.mem u T) (su : V.sub x u) : V.sub a u := by
    intro i mi
    obtain ⟨r,lt,all⟩ := (rule i).mp mi
    exact cut_below (cuts _ mu) lt (all _ mu su)
  obtain ⟨p,hit⟩ := cx.1
  obtain ⟨q,sq,n⟩ := (cuts t mt).2.1
  have ca : SignedCut V a := by
    refine ⟨⟨_,xa _ hit⟩,⟨_,sq,fun m => n (lower t mt le _ m)⟩,?_,?_⟩
    · intro i mi
      obtain ⟨r,lt,all⟩ := (rule i).mp mi
      obtain ⟨j,ij,jr⟩ := lessQ_between lt
      exact ⟨(lessQ_iff.mp lt).1,_,(rule _).mpr ⟨_,jr,all⟩,(lessQ_iff.mp ij).2.2⟩
    intro i j si mj lt
    obtain ⟨r,jr,all⟩ := (rule j).mp mj
    exact (rule _).mpr ⟨_,lessQ_trans (lessQ_iff.mpr ⟨si,(lessQ_iff.mp jr).1,lt⟩) jr,all⟩
  have sa := (hs _).mpr ca
  refine ⟨a,(dif _).mpr ⟨sa,?_⟩,xa,lower⟩
  intro bad
  obtain ⟨l,r,_,⟨ml,s,sr,no⟩,all⟩ := op _ sa bad
  obtain ⟨j,sj,jr⟩ := lessQ_between sr
  apply no
  refine (rule _).mpr ⟨_,sj,?_⟩
  intro u mu su
  by_contra neg
  exact ((dif u).mp mu).2 (all _ ((dif _).mp mu).1 ⟨lower _ mu su _ ml,j,jr,neg⟩)

end
end IU11122
