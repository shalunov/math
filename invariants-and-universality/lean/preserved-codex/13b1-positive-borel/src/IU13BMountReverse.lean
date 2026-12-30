import IU13BMountUncollapse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

theorem reverse_family {U L : M.obj} (a : codes M n X U) (b : codes M n P V)
    (k : Closed M n X P U V L) :
    ∃ R, Closed M n P X V U R ∧ ∀ E D, M.atPair R E D → M.atPair L D E := by
  obtain ⟨R,r⟩ := M.relate (M.power V) (M.power U) (M.env L)
    (fun z => M.atPair (z 2) (z 1) (z 0)) (by sets16410)
  change M.Rel (M.power V) (M.power U) R (fun E D => M.atPair L D E) at r
  have read E D (h : M.atPair R E D) : M.atPair L D E := by
    obtain ⟨x,y,v,u,eq⟩ := r.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact (r.2 _ _ v u).mp h
  have put E D (v : M.sub E V) (u : M.sub D U) := (r.2 E D ((M.laws.power_spec _ _).mpr v)
    ((M.laws.power_spec _ _).mpr u)).mpr
  have sub E D (h : M.atPair R E D) : M.sub E V ∧ M.sub D U := by
    obtain ⟨x,y,v,u,eq⟩ := r.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact ⟨(M.laws.power_spec _ _).mp v,(M.laws.power_spec _ _).mp u⟩
  refine ⟨R,?_,read⟩
  constructor
  · intro i j ni nj E D g
    rcases g with ⟨x,y⟩|⟨x,y⟩
    · exact put E D (fun _ z => ((x _).mp z).1) (fun _ z => ((y _).mp z).1)
        (k.atoms i j ni nj _ _ (.inl ⟨y,x⟩))
    exact put E D (fun _ z => ((x _).mp z).1) (fun _ z => ((y _).mp z).1)
      (k.atoms i j ni nj _ _ (.inr ⟨y,x⟩))
  · intro E D ed F G f g
    exact put F G (fun _ z => ((f _).mp z).1) (fun _ z => ((g _).mp z).1)
      (k.neg _ _ (read _ _ ed) _ _ g f)
  · intro E D F G ed fg S T s t
    exact put S T (fun x z => (sub _ _ ed).1 x ((s _).mp z).1)
      (fun x z => (sub _ _ ed).2 x ((t _).mp z).1)
      (k.conj _ _ _ _ (read _ _ ed) (read _ _ fg) _ _ t s)
  intro i ni E D ed F G f g
  refine put F G ?_ ?_ (k.some _ ni _ _ (read _ _ ed) _ _ g f)
  · intro x xf
    obtain ⟨_,_,m,_⟩ := (f _).mp xf
    exact (b _).mpr m
  intro x xg
  obtain ⟨_,_,m,_⟩ := (g _).mp xg
  exact (a _).mpr m
end IU13B1.Neeman
