import IU4102OffsetRecursion
import IU4102AllPrefixUpper
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


theorem packOffsetBank (H : ZF V) {w a L C E Q Z d U : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (cnt : emb (el a) (el w)) (da : d ∈ a)
    (slots : ∀ i, i ∈ a → lim i → ∀ n, LadderDomain L i n ↔ n ∈ w)
    (gu : fam U (el Z))
    (types : ∀ D J, val U D J → fam J (el d) ∧ ∀ i f, val J i f → RankedRoster w C i f) :
    ∃ f, PrefixUpperCode Z C E U d f := by
  obtain ⟨L',C',E',Q',l',t',lEq,cEq,eEq,_⟩ := actualInitialTower H ha (.inl da) tw lad
  obtain ⟨I,hI,ii⟩ := cnt
  obtain ⟨I',rI⟩ := pastExists H I d
  have cnt' : emb (el d) (el w) :=
    ⟨I',pastMaps hI (ha.1 d da) rI,fun x y n xn yn =>
      ii x y n ((valPast rI).mp xn).2 ((valPast rI).mp yn).2⟩
  have dom (i : V) (id' : le i d) (li : lim i) (n : V) : LadderDomain L' i n ↔ n ∈ w :=
    (exists_congr fun r => lEq i n r id').trans
      (slots i (id'.elim (ha.1 d da i) (fun e => e.symm ▸ da)) li n)
  have types' (D J : V) (dj : val U D J) :
      fam J (el d) ∧ ∀ i f, val J i f → RankedRoster w C' i f := by
    obtain ⟨gJ,hJ⟩ := types D J dj
    refine ⟨gJ,?_⟩
    intro i f jf
    exact retype (hJ i f jf) fun _ x kx =>
      (cEq i x (.inl (typed gJ jf).1)).mpr (typed (hJ i f jf) kx).2
  obtain ⟨f,gf,ef⟩ := actualAllPrefixUpperMaps H hw (ordMember ha da) l' t' dom cnt' gu types' d (.inr rfl)
  refine ⟨f,retype gf (fun _ y h => (cEq d y (.inr rfl)).mp (typed gf h).2),?_⟩
  intro D D' x y dx uy
  refine ((eEq d x y (.inr rfl)).symm.trans (ef D D' x y dx uy)).trans ?_
  refine forall_congr' fun i => imp_congr_right fun id' => ?_
  have eq := fun x y => eEq i x y (.inl id')
  simp only [EvaluatedMatch,hit,eq]

theorem alignedHit {w C E i b B Z m D U J T f g r s : V}
    (gf : RankedRoster w C i f) (gg : RankedRoster w C i g)
    (gm : SlotMap w Z C b m) (em : Aligned B E i b m)
    (dj : val B D J) (ut : val B U T) (jf : val J i f) (tg : val T i g)
    (dr : val m D r) (us : val m U s) :
    hit E i f g ↔ hit E b r s := by
  have whole {a f g : V} (p : RankedRoster w C a f) (q : RankedRoster w C a g) :
      hit E a f g ↔ SelectedMatch E a w w f g := by
    constructor
    · intro e k x _ kx
      obtain ⟨l,y,ly,xy⟩ := e k x kx
      exact ⟨l,y,(typed q ly).1,ly,xy⟩
    · intro e k x kx
      obtain ⟨l,y,_,ly,xy⟩ := e k x (typed p kx).1 kx
      exact ⟨l,y,ly,xy⟩
  exact (whole gf gg).trans ((alignedMask gf gg gm em dj ut jf tg dr us).trans
    (whole (typed gm dr).2 (typed gm us).2).symm)

theorem OffsetHistory.transposeBank (H : ZF V) {w a Z C B E u v T d f : V}
    (hist : OffsetHistory w Z C B E u a T)
    (ha : ord a) (va : le v a) (od : ord d)
    (gf : graph f (el d) (fun r => r ∈ v ∧ r ∉ u))
    (onto : ∀ r, r ∈ v → r ∉ u → ∃ b, val f b r)
    (mon : ∀ b c r s, val f b r → val f c s → (b ∈ c ↔ r ∈ s)) :
    ∃ U, fam U (el Z) ∧
      (∀ D J, val U D J → fam J (el d) ∧ ∀ i g, val J i g → RankedRoster w C i g) ∧
      ∀ D J b r m g, val U D J → val f b r → val T r m → val J b g → val m D g := by
  let item := fun D b g => ∃ r m, val f b r ∧ val T r m ∧ val m D g
  have entry {b r m : V} (br : val f b r) (rm : val T r m) :=
    (hist.read H rm (restrictTail H (leOrd ha va) od gf onto mon br)).1
  obtain ⟨U,gu,eu⟩ := codedBank (Z := Z) (w := d) (T := fun _ => True) H item
    (ex (ex (both (valF 5 3 1) (both (valF 6 1 0) (valF 0 4 2))))) (push f fun _ => T)
    (by intros; simp only [item,exS,andS,valS,push]) (by
      intro D b dz bd
      obtain ⟨r,br⟩ := total gf bd
      obtain ⟨m,rm⟩ := total hist.1 (subOfLe ha va r (typed gf br).2.1)
      have gm := entry br rm
      obtain ⟨g,dg⟩ := total gm dz
      refine ⟨g,trivial,fun h => ⟨?_,fun e => ⟨r,m,br,rm,e.symm ▸ dg⟩⟩⟩
      rintro ⟨r',m',br',rm',dh⟩
      have er := unique gf br' br
      subst r'
      exact unique gm ((unique hist.1 rm' rm) ▸ dh) dg)
  refine ⟨U,retype gu (fun _ _ _ => trivial),fun D J dj => ⟨(typed gu dj).2,?_⟩,?_⟩
  · intro b g bg
    obtain ⟨r,m,br,rm,dg⟩ := eu D J b g dj bg
    exact (typed (entry br rm) dg).2
  · intro D J b r m g dj br rm bg
    obtain ⟨r',m',br',rm',dg⟩ := eu D J b g dj bg
    have er := unique gf br' br
    subst r'
    exact (unique hist.1 rm' rm) ▸ dg

end IU4102.Native
