import IU846MaskLevels

/-! All rows of the array and the array itself are sets in the model.
The detector uses the geometrically shifted union at the representative
level, before quotienting. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
namespace IU846.Dense
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K L H g i T n f J y x a : M}

def maskTest (d : Data M) (H g i T : M) :=
  IU842.rel T (IU842.N d.w) (fun _ => True) ∧
    ∀ n a, IU842.G T n a ↔ IU842.e n d.w ∧ level d H g i n a

theorem maskTestExists (h : d.Inputs K) (H g i : M) :
    ∃! T, maskTest d H g i T := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨T,fT,eT⟩ := (zf842 h.zf).assign d.w (level d H g i) (by fm)
    (fun _ => True) (fun _ _ => levelExists h _ _ _ _) (by intros; trivial)
  refine ⟨T,⟨fT.1,eT⟩,?_⟩
  rintro V ⟨fV,eV⟩
  exact graphExt h.zf fV fT.1 (fun _ _ => (eV _ _).trans (eT _ _).symm)

theorem validMask (h : d.Inputs K) (hl : d.fair L) (wh : spec H d.word)
    (mt : maskTest d H g i T) : d.test L T := by
  have ty (n a : M) (na : ap T n a) : rel d.word d.word a := by
    intro p pa
    obtain ⟨s,t,sh,th,st⟩ := ((mt.2 _ _).mp na).2.1 _ pa
    exact ⟨s,t,(wh _).mp sh,(wh _).mp th,st⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p pt
    obtain ⟨n,a,nn,_,op⟩ := mt.1 p pt
    exact ⟨n,a,nn,ty n a ⟨p,pt,op⟩,op⟩
  · intro n nn
    obtain ⟨a,la,u⟩ := levelExists h H g i n
    have na := (mt.2 n a).mpr ⟨nn,la⟩
    exact ⟨a,⟨ty n a na,na⟩,fun b e => u b ((mt.2 _ _).mp e.2).2⟩
  · intro n a y na _ yc
    obtain ⟨nn,la⟩ := (mt.2 _ _).mp na
    exact levelSlot h hl wh nn la yc

theorem maskArray (h : d.Inputs K) (hl : d.fair L) (wh : spec H d.word) (g : M) :
    ∃ f, fn d.N (d.test L) f ∧ ∀ i T, ap f i T → maskTest d H g i T := by
  have : Nonempty M := ⟨d.z⟩
  have hd : IU842.D₂ (maskTest d H g) := by
    unfold IU842.D₂ maskTest IU842.rel
    simp only [true_and]
    fm
  obtain ⟨f,ff,ef⟩ := (zf842 h.zf).assign d.w (maskTest d H g) hd
    (d.test L) (fun _ _ => maskTestExists h _ _ _) (fun _ _ _ => validMask h hl wh)
  exact ⟨f,fn842.mp ff,fun _ _ t => ((ef _ _).mp t).2⟩

open Data (rect pieces combined)

theorem unionRect (eq : spec a (combined f J n)) (x y : M) :
    rect a x y ↔ ∃ i b, pieces f J n i b ∧ rect b x y := by
  constructor
  · rintro ⟨s,t,⟨p,e,st⟩,sx,ty⟩
    obtain ⟨i,b,pb,bp⟩ := (eq _).mp e
    exact ⟨i,b,pb,s,t,⟨p,bp,st⟩,sx,ty⟩
  · rintro ⟨i,b,pb,s,t,⟨p,e,st⟩,sx,ty⟩
    exact ⟨s,t,⟨p,(eq _).mpr ⟨i,b,pb,e⟩,st⟩,sx,ty⟩

theorem representativeUnion (h : d.Inputs K) (hl : d.fair L)
    (ff : fn d.N (d.test L) f) :
    ∃ U, d.test L U ∧ ∀ n a, ap U n a → ∀ i V, ap f i V →
      ∃ k b, d.N k ∧ k ≠ d.z ∧ ap V k b ∧ ∀ x y, rect b x y → rect a x y := by
  obtain ⟨J,sj,geom⟩ := budgets h hl
  obtain ⟨U,eq,fu⟩ := Data.levelSequence h.zf f J
  have dec {n i b : M} (nn : d.N n) (p : pieces f J n i b) :
      rel d.word d.word b ∧ ∃ j k, d.na n i j ∧ sc j k ∧ k ≠ d.z ∧
        ∀ y, E y d.C → d.slot L k (fun x => rect b x y) := by
    obtain ⟨V,j,k,_,iv,nij,jk,kz,kb⟩ := Data.piecesFrom sj ff nn p
    have tv := (apTyped ff.1 iv).2
    exact ⟨(apTyped tv.1.1 kb).2,j,k,nij,jk,kz,fun y => tv.2 k b y kb kz⟩
  have ty : ∀ n a, ap U n a → rel d.word d.word a := by
    intro n a na p pa
    obtain ⟨nn,ea⟩ := (eq _ _).mp na
    obtain ⟨_,_,piece,pe⟩ := (ea p).mp pa
    exact (dec nn piece).1 p pe
  refine ⟨U,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro p pu
    obtain ⟨n,a,nn,_,op⟩ := fu.1 p pu
    exact ⟨n,a,nn,ty n a ⟨p,pu,op⟩,op⟩
  · intro n nn
    obtain ⟨a,⟨_,na⟩,_⟩ := fu.2 _ nn
    exact ⟨a,⟨ty _ _ na,na⟩,fun _ e => apUnique fu e.2 na⟩
  · intro n a y na nz yc
    obtain ⟨nn,ea⟩ := (eq _ _).mp na
    change d.slot L n (fun x => rect a x y)
    simp only [unionRect ea]
    apply geom f n y nn nz yc (fun _ ni => Data.piecesUnique h.zf sj ff nn ni)
    intro i b p
    obtain ⟨rb,j,k,nij,jk,_,sy⟩ := dec nn p
    exact ⟨rb,j,k,nij,jk,sy _ yc⟩
  · intro n a na i V iv
    obtain ⟨nn,ea⟩ := (eq _ _).mp na
    obtain ⟨b,p,_⟩ := Data.piecesUnique h.zf sj ff nn (apTyped ff.1 iv).1
    obtain ⟨W,_,k,_,iw,_,_,kz,kb⟩ := Data.piecesFrom sj ff nn p
    obtain rfl := apUnique ff iv iw
    exact ⟨k,b,(apTyped (apTyped ff.1 iv).2.1.1 kb).1,kz,kb,
      fun _ _ e => (unionRect ea _ _).mpr ⟨i,b,p,e⟩⟩

end IU846.Dense
