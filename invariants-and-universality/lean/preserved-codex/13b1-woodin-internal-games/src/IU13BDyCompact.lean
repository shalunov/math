import IU13BDyGlue
import FiniteConditions16410

/-! Compactness for the actual subspace topology of a closed image of Cantor space. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

theorem union_finite (h : Finite M M.omega A) (k : Finite M M.omega B) :
    ∃ C, Finite M M.omega C ∧ ∀ z, M.mem z C ↔ M.mem z A ∨ M.mem z B := by
  obtain ⟨_,a',b'⟩ := h
  obtain ⟨_,c',d'⟩ := k
  obtain ⟨i,hi,m⟩ := finite_union (finite_of_le b' a') (finite_of_le d' c')
  refine ⟨_,⟨i,hi,small_of_equinum m⟩,?_⟩
  intro z
  rw [M.laws.union_spec]
  constructor
  · rintro ⟨V,hv,k⟩
    exact ((M.laws.pair_spec _ _ _).mp hv).elim
      (fun e => .inl (e ▸ k)) (fun e => .inr (e ▸ k))
  · rintro (p'|p')
    · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),p'⟩
    · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),p'⟩

def Avoid (M : ZFCModel.{u}) (K f A C : M.obj) :=
  ∀ x, M.mem x C ↔ M.mem x K ∧ ¬ ∃ V, M.mem V A ∧ InverseAt M f x V

theorem avoid (K f A : M.obj) : ∃ C, Avoid M K f A C :=
  M.cut K (push A (M.env f)) (fun t => ¬∃ V, M.mem V (t 1) ∧ InverseAt M (t 2) (t 0) V)
    (by unfold InverseAt; int16410)

theorem compact_image (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (m : Cont M (M.power M.omega) T Y t f)
    (k : Closed M (M.power M.omega) T K)
    (d : Image M f K D) (sp : Subspace M D t r) :
    Compact M D r := by
  intro O h cover
  apply Classical.byContradiction
  intro no
  obtain ⟨F,v'⟩ := M.cut (M.power K) (push O (push M.omega (push K (M.env f))))
    (fun s => ∃ A, M.sub A (s 1) ∧ Finite M (s 2) A ∧ Avoid M (s 3) (s 4) A (s 0)) (by
      unfold Finite Avoid InverseAt
      sets16410)
  have e (C) : M.mem C F ↔ ∃ A, M.sub A O ∧ Finite M M.omega A ∧ Avoid M K f A C :=
    (v' _).trans ⟨And.right,fun p' => ⟨(M.laws.power_spec _ _).mpr (by
      obtain ⟨A,_,_,a'⟩ := p'
      exact fun x mx => ((a' x).mp mx).1),p'⟩⟩
  have dir : Directed M F := by
    constructor
    · intro C mc
      obtain ⟨A,s,t',w⟩ := (e _).mp mc
      apply Classical.byContradiction
      intro empty
      refine no ⟨A,s,t',?_⟩
      intro y my
      obtain ⟨x,mx,rfl⟩ := (d _).mp my
      apply Classical.byContradiction
      intro bad
      refine empty ⟨_,(w x).mpr ⟨mx,?_⟩⟩
      rintro ⟨V,mv,z,q',n⟩
      exact bad ⟨V,mv,(map_at m.1 q').symm ▸ n⟩
    · intro C E mc me
      obtain ⟨A,s,t',w⟩ := (e _).mp mc
      obtain ⟨B,s',t'',w'⟩ := (e _).mp me
      obtain ⟨U,z,q'⟩ := union_finite t' t''
      obtain ⟨P,p'⟩ := avoid (M := M) K f U
      refine ⟨P,(e _).mpr ⟨U,fun _ n => ((q' _).mp n).elim (s _) (s' _),z,p'⟩,?_,?_⟩
      · intro x mx
        obtain ⟨kx,j'⟩ := (p' _).mp mx
        exact (w _).mpr ⟨kx,fun ⟨V,mv,y⟩ => j' ⟨V,(q' _).mpr (.inl mv),y⟩⟩
      · intro x mx
        obtain ⟨kx,j'⟩ := (p' _).mp mx
        exact (w' _).mpr ⟨kx,fun ⟨V,mv,y⟩ => j' ⟨V,(q' _).mpr (.inr mv),y⟩⟩
  obtain ⟨x,mx,g'⟩ := cluster dir
  have mn : Finite M M.omega M.empty := ⟨_,M.laws.infinity.1.1,M.refl_bound _⟩
  have kx : M.mem x K := by
    apply Classical.byContradiction
    intro nx
    obtain ⟨V,mv,n⟩ := k.2
    obtain ⟨i,hi,w⟩ := ((ct _).mp mv).2 _ ((n _).mpr ⟨mx,nx⟩)
    obtain ⟨C,a'⟩ := avoid (M := M) K f M.empty
    obtain ⟨y,my,q'⟩ := g' _ hi _ ((e _).mpr ⟨_,fun _ l => (M.laws.empty_spec _ l).elim,mn,a'⟩)
    have ky := ((a' _).mp my).1
    exact ((n _).mp (w y (k.1 _ ky) q')).2 ky
  obtain ⟨V,mv,p'⟩ := cover _ ((d _).mpr ⟨x,kx,rfl⟩)
  obtain ⟨W,mw,r'⟩ := (sp _).mp (h _ mv)
  obtain ⟨i,hi,q'⟩ := local_tape ct m mx mw ((r' _).mp p').2
  obtain ⟨A,a',w⟩ := finite_add mn V
  have s : M.sub A O := fun _ z => ((w _).mp z).elim
    (fun n => (M.laws.empty_spec _ n).elim) fun n => n.symm ▸ mv
  obtain ⟨C,c'⟩ := avoid (M := M) K f A
  obtain ⟨y,my,l⟩ := g' _ hi _ ((e _).mpr ⟨A,s,a',c'⟩)
  obtain ⟨ky,j'⟩ := (c' _).mp my
  have v := k.1 _ ky
  exact j' ⟨V,(w _).mpr (.inr rfl),_,(m.1.2 _ v).2,
    (r' _).mpr ⟨(d _).mpr ⟨y,ky,rfl⟩,q' y v l⟩⟩

end IU13B.ModelBT.Line.Dyad
