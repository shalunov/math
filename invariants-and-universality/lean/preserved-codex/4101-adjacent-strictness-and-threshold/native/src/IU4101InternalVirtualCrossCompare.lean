import IU4101InternalVirtualSuccessorCompare
import IU4102RealMasks
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4102.Native IU4103.Form
universe u
variable {V : Type u} [Membership V V]

theorem cross_limit_ground_path_iff (H : ZF V)
    {w a A L C E Q W W' R R' i g g' b b' p p' x y : V}
    (tw : tower w a L C E Q) (ia : le i a) (il : lim i)
    (dom : ∀ n, LadderDomain L i n ↔ n ∈ w)
    (px : PathOutput w L W R i p x) (py : PathOutput w L W' R' i p' y)
    (tx : NaturalTrack w A g b p) (ty : NaturalTrack w A g' b' p')
    (xt : row C i x) (yt : row C i y)
    (prior : ∀ n k u v c d : V, rel L i n k → PhysicalPick w L W R i p n u →
      PhysicalPick w L W' R' i p' n v → val b n c → val b' n d →
      (rel E k u v ↔ c = d)) :
    rel E i x y ↔ b = b' := by
  have both : rel E i x y ↔
      ∀ n j u v : V, rel L i n j → val x n u → val y n v → rel E j u v := by
    constructor
    · intro r
      rcases ((IU4101.relSame H tw ia).mp r).2.2 with ⟨empty,_⟩|⟨j,s,_,_⟩|⟨_,h⟩
      · exact (il.1 empty).elim
      · exact (il.2 ⟨j,s⟩).elim
      · exact h
    · intro h
      exact (IU4101.relSame H tw ia).mpr ⟨xt,yt,.inr (.inr ⟨il,h⟩)⟩
  have agree (h : ∀ n j u v : V, rel L i n j → val x n u → val y n v → rel E j u v)
      (n c d : V) (bc : val b n c) (bd : val b' n d) : c = d := by
    have nw := (typed tx.2.1 bc).1
    obtain ⟨j,jh⟩ := (dom n).mpr nw
    obtain ⟨u,ux⟩ := total px.1 nw
    obtain ⟨v,vy⟩ := total py.1 nw
    exact (prior n j u v c d jh ((px.2 n u).mp ux).2 ((py.2 n v).mp vy).2 bc bd).mp
      (h n j u v jh ux vy)
  refine both.trans ⟨fun r => graphValUnique H tx.2.1 ty.2.1 (fun n c => ?_),?_⟩
  · constructor
    · intro bc
      obtain ⟨d,bd⟩ := total ty.2.1 (typed tx.2.1 bc).1
      exact (agree r n c d bc bd).symm ▸ bd
    · intro bc
      obtain ⟨d,bd⟩ := total tx.2.1 (typed ty.2.1 bc).1
      exact agree r n d c bd bc ▸ bd
  · rintro rfl n j u v jn xu yv
    have nw := (dom n).mp ⟨j,jn⟩
    obtain ⟨c,bc⟩ := total tx.2.1 nw
    exact (prior n j u v c c jn ((px.2 n u).mp xu).2 ((py.2 n v).mp yv).2 bc bc).mpr rfl


theorem cross_selected_subset {w A g h E j f f' S T M N C : V}
    (left : maps g w A) (right : maps h w A)
    (ontoL : ∀ x : V, x ∈ A → ∃ n : V, val g n x)
    (ontoR : ∀ x : V, x ∈ A → ∃ n : V, val h n x)
    (prev : graph f (el w) (row C j)) (prev' : graph f' (el w) (row C j))
    (link : ∀ k l x y u v : V, val g k x → val h l y → val f k u → val f' l v →
      (rel E j u v ↔ x = y))
    (sS : sub S A) (sT : sub T A) (mS : MaskFor w g S M) (mT : MaskFor w h T N) :
    SelectedMatch E j M N f f' ↔ sub S T := by
  constructor
  · intro match' x xs
    obtain ⟨k,km,kg⟩ := (mask_exact left ontoL sS mS x).mp xs
    obtain ⟨u,ku⟩ := total prev (typed left kg).1
    obtain ⟨l,v,ln,lv,hv⟩ := match' k u km ku
    obtain ⟨y,ly⟩ := total right (typed prev' lv).1
    have e := (link k l x y u v kg ly ku lv).mp hv
    exact e.symm ▸ (mask_exact right ontoR sT mT y).mpr ⟨l,ln,ly⟩
  · intro sub' k u km ku
    obtain ⟨_,x,kx,xs⟩ := (mS k).mp km
    obtain ⟨l,ln,lx⟩ := (mask_exact right ontoR sT mT x).mp (sub' x xs)
    obtain ⟨v,lv⟩ := total prev' (typed right lx).1
    exact ⟨l,v,ln,lv,(link k l x x u v kx lx ku lv).mpr rfl⟩

theorem cross_successor_ground_subsets (H : ZF V)
    {w a A L C E Q i j g h f f' S T : V} {p q : Option V}
    (hw : omega w) (ha : ord a) (tw : tower w a L C E Q) (lad : ladder w a L)
    (ia : le i a) (sji : succ j i)
    (left : maps g w A) (right : maps h w A)
    (ontoL : ∀ x : V, x ∈ A → ∃ n : V, val g n x)
    (ontoR : ∀ x : V, x ∈ A → ∃ n : V, val h n x)
    (prev : graph f (el w) (row C j)) (prev' : graph f' (el w) (row C j))
    (link : ∀ k l x y u v : V, val g k x → val h l y → val f k u → val f' l v →
      (rel E j u v ↔ x = y))
    (sS : sub S A) (sT : sub T A) (cp : ParentIn C j p) (cq : ParentIn C j q) :
    ∃ x y : V, row C i x ∧ row C i y ∧ (rel E i x y ↔ S = T ∧ ParentEq E j p q) := by
  obtain ⟨m,hm⟩ := mask_exists H w g S
  obtain ⟨n,hn⟩ := mask_exists H w h T
  obtain ⟨x,y,hx,hy,z⟩ := codeAddressedSuccessor H hw ha tw lad ia sji
    (fun k hk => ((hm k).mp hk).1) (fun k hk => ((hn k).mp hk).1)
    prev prev' cp cq
  have ja := leTrans ha (.inl (succMem sji)) ia
  have symmetry := (IU4101.towerEquiv H tw lad ha ja).2.1
  have reverse (l k y x v u : V) (hl : val h l y) (hk : val g k x)
      (lv : val f' l v) (ku : val f k u) :
      rel E j v u ↔ y = x := by
    refine ⟨fun e => ((link k l x y u v hk hl ku lv).mp (symmetry _ _ e)).symm,
      fun e => symmetry _ _ ((link k l x y u v hk hl ku lv).mpr e.symm)⟩
  have one := cross_selected_subset left right ontoL ontoR prev prev' link sS sT hm hn
  have other := cross_selected_subset right left ontoR ontoL prev' prev reverse sT sS hn hm
  refine ⟨x,y,hx,hy,z.trans ?_⟩
  exact ⟨fun ⟨l,r,par⟩ => ⟨ext H (fun u => ⟨one.mp l u,other.mp r u⟩),par⟩,
    fun ⟨e,par⟩ => by subst T; exact ⟨one.mpr (fun _ t => t),other.mpr (fun _ t => t),par⟩⟩


theorem base_bits_for_subset (H : ZF V) {w U : V} (hw : omega w) (us : sub U w) :
    ∃ x, graph x (el w) Bits ∧ SupportBits w x U := by
  classical
  obtain ⟨z,zw,hz⟩ := hw.1.1
  obtain ⟨one,_,so⟩ := hw.1.2 z zw
  have on : ¬ void one := fun h => h z (succMem so)
  let R (i y : V) : Prop := (i ∈ U ∧ y = one) ∨ (i ∉ U ∧ y = z)
  obtain ⟨x,gx,rx⟩ := makeGraph (A := el w) (B := Bits) H ⟨w,fun _ => Iff.rfl⟩ R
    (ex (both (pairF 1 2 0) (alt (both (.mem 2 3) (.eq 0 4))
      (both (.imp (.mem 2 3) .bot) (.eq 0 5)))))
    (push U (push one fun _ => z))
    (by intros; simp only [R,exS,andS,orS,pairS,sat,push])
    (by
      rintro _ _ _ (⟨_,rfl⟩|⟨_,rfl⟩)
      · exact .inr ⟨z,hz,so⟩
      · exact .inl hz)
    (by
      intro i _
      by_cases h : i ∈ U
      · exact ⟨one,fun y => ⟨fun r => r.elim And.right (fun n => (n.1 h).elim),
          fun e => .inl ⟨h,e⟩⟩⟩
      · exact ⟨z,fun y => ⟨fun r => r.elim (fun n => (h n.1).elim) And.right,
          fun e => .inr ⟨h,e⟩⟩⟩)
  refine ⟨x,gx,fun n => ?_⟩
  constructor
  · intro nu
    exact ⟨us n nu,one,(rx n one).mpr ⟨us n nu,.inl ⟨nu,rfl⟩⟩,on⟩
  · rintro ⟨_,v,nv,non⟩
    rcases ((rx n v).mp nv).2 with yes|no
    · exact yes.1
    · exact (non (no.2.symm ▸ hz)).elim

theorem base_virtual_roster (H : ZF V) {w K f : V} (hw : omega w)
    (fm : maps f w K) (legal : ∀ U : V, U ∈ K → sub U w) :
    ∃ R : V, RealRoster w R ∧ ∀ i x : V, val R i x ↔ i ∈ w ∧
      ∃ U : V, val f i U ∧ graph x (el w) Bits ∧ SupportBits w x U := by
  apply makeGraph (A := el w) (B := fun x => graph x (el w) Bits) H ⟨w,fun _ => Iff.rfl⟩
    (fun i x => ∃ U, val f i U ∧ graph x (el w) Bits ∧ SupportBits w x U)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0)
      (both (binaryGraphF 5 1) (supportBitsF 5 1 0))))))
    (push f fun _ => w)
    (by intros; simp only [exS,andS,pairS,valS,binaryGraphS,supportBitsS,push]; exact Iff.rfl)
    (fun _ _ _ ⟨_,_,h,_⟩ => h)
  intro i iw
  obtain ⟨U,fu⟩ := total fm iw
  obtain ⟨x,gx,sup⟩ := base_bits_for_subset H hw (legal U (typed fm fu).2)
  refine ⟨x,fun y => ⟨?_,fun e => ⟨U,fu,e.symm ▸ gx,e.symm ▸ sup⟩⟩⟩
  rintro ⟨V',fv,gy,sup'⟩
  exact (bitSupportExact H gy gx sup' sup).mp (unique fm fv fu)

end IU4101InternalCollapse
