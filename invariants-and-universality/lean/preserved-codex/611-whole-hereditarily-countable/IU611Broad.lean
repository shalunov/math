import IU611Paired

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

structure Panel (M : Sets.{u}) [ZF M] (c r u p b : M.obj) : Prop where
  pairs : Pairs M c b
  point : ∀ x, M.mem x p → ∃ y, M.atPair b x y
  orient : ∀ {o x y}, Flip M o b x y → M.mem x p ∧ M.mem y p ∧
    M.mem x c ∧ M.mem y c ∧
    ∀ v, Invariant M c r v → OD M u u v → (M.mem x v ↔ M.mem y v)

theorem partnerPanel (hc : Cantor M c) (e : EquivalenceOn M c r) (od : OD M u u r)
    (bad : BadSet M c r u a) (cond : Conditions M u a s) (start : M.mem p s)
    (part : Partners M c r u p b) : Panel M c r u p b := by
  refine ⟨part.pairs,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,t⟩ := twinInCondition hc e od bad cond start hx
    exact ⟨y,(part _).mpr ⟨_,_,rfl,hx,hy,t⟩⟩
  intro o x y h
  obtain ⟨i,j,k⟩ := part.orient e h
  exact ⟨i,j,k.1,k.2.1,k.2.2.2⟩

theorem within (sub : M.sub a c) (co : Conditions M u a s) (hp : M.mem p s) : M.sub p c :=
  fun _ l => sub _ (((co _).mp hp).1 _ l)

theorem badSub (bad : BadSet M c r u a) : M.sub a c := by
  intro x m
  obtain ⟨_,k⟩ := (bad _).mp m
  exact k.1

theorem decideGrid (hc : Cantor M c) (sub : M.sub a c) (co : Conditions M u a s)
    (g : Grid M r s h) (hi : M.mem i M.omega) :
    ∃ d, Dense M h d ∧ ∀ w, M.mem w d → Decides M w i := by
  obtain ⟨d,m⟩ := separate h (P:=fun w => Decides M w i) (by unfold Decides Locks;repeat' foStep)
  refine ⟨_,⟨fun _ e => ((m _).mp e).1,?_⟩,fun _ e => ((m _).mp e).2⟩
  intro w hw
  obtain ⟨p,q,hp,hq,⟨x,y,hx,hy,e⟩,v⟩ := (g _).mp hw
  have ax := (((hc _).mp (within sub co hp _ hx)).2 _ hi)
  have ay := (((hc _).mp (within sub co hq _ hy)).2 _ hi)
  obtain ⟨p',a,b,l,t⟩ := restrictBits co hp hx hi (twoSub M _ ax.1) ax.2
  obtain ⟨q',d,f,k,u⟩ := restrictBits co hq hy hi (twoSub M _ ay.1) ay.2
  obtain ⟨_,n⟩ := productExists p' q'
  have w0 := (g _).mpr ⟨_,_,a,d,⟨_,_,l,k,e⟩,n⟩
  refine ⟨_,(m _).mpr ⟨w0,_,_,ax.1,ay.1,?_⟩,productSub n v b f⟩
  intro x y m
  obtain ⟨_,_,i,j,v⟩ := (n _).mp m
  obtain ⟨rfl,rfl⟩ := orderedEq.mp v
  exact ⟨t _ i,u _ j⟩

theorem sideExists (o : Bool) (h : Panel M c r u p b)
    (k : Conditions M u b t) (hi : M.mem i t) (l : Conditions M u a s) (hp : M.mem p s) :
    ∃ d, Side M o i d ∧ M.mem d s := by
  obtain ⟨ib,ne,oi⟩ := (k _).mp hi
  obtain ⟨d,m⟩ := separate p (P:=fun x => ∃ y, Flip M o i x y)
    (by repeat' first | apply flipD | foStep)
  have w : Side M o i d := fun _ => (m _).trans (and_iff_right_of_imp
    fun ⟨_,u⟩ => (h.orient (u.sub ib)).1)
  refine ⟨d,w,(l _).mpr ⟨fun _ v => ((l _).mp hp).1 _ ((m _).mp v).1,?_,?_⟩⟩
  · obtain ⟨_,n,_⟩ := z.foundation _ ne
    obtain ⟨x,y,_,_,rfl⟩ := h.pairs _ (ib _ n)
    intro empty
    cases o
    · exact z.empty_spec x (empty ▸ (w x).mpr ⟨y,n⟩)
    exact z.empty_spec y (empty ▸ (w y).mpr ⟨x,n⟩)
  apply odFrom oi (P:=Side M o)
  · intro α E I D hi hd;unfold Side;repeat' first | apply flipPure | pureStep
  exact fun _ => ⟨fun g => z.ext _ _ (fun i => (g i).trans (w i).symm),fun eq => eq.symm ▸ w⟩

end IU611.Fusion
