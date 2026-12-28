import IU4101RichPhysical
import IU4101RichBanks
import IU4101SyncRows
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

theorem BankRead.maps_row {g w I B Slots F i f : V}
    (read : BankRead g w I B Slots F) (fi : val F i f) :
    ∃ K, val B i K ∧ maps f w K := by
  obtain ⟨_,K,_,ik,_,row'⟩ := (read.2 i f).mp fi
  exact ⟨K,ik,row'.1⟩

theorem PhysicalTable.maps_row {g w I a L W B Slots F U i u : V}
    (tab : PhysicalTable w a L W I F U) (read : BankRead g w I B Slots F)
    (ui : val U i u) : ∃ K, val B i K ∧ maps u w K := by
  obtain ⟨_,f,fi,_⟩ := (tab.2 i u).mp ui
  obtain ⟨K,ik,fm⟩ := read.maps_row fi
  exact ⟨K,ik,physical_table_maps read.1 tab fi ui fm⟩

theorem PhysicalTable.sync_input {g w I a L W B Slots F U : V}
    (tab : PhysicalTable w a L W I F U) (bs : RichBanks w I L B)
    (read : BankRead g w I B Slots F)
    (seen : ∀ i f k b n x, val F i f → lim i → val f k b → val b n x →
      ∃ j t d, rel L i n j ∧ val F j t ∧ d ∈ w ∧ val t d x) :
    SyncInput w I L F U := by
  refine ⟨read.1,tab.1,?_,?_,?_⟩
  · intro i u ui
    obtain ⟨K,ik,um⟩ := tab.maps_row read ui
    exact ⟨K,um,bs.base i K ik⟩
  · intro i u k b ui li kb
    obtain ⟨K,ik,um⟩ := tab.maps_row read ui
    exact (bs.paths i K ik li b (typed um kb).2).1
  · intro i u k b n x ui li kb nx
    obtain ⟨_,f,fi,_⟩ := (tab.2 i u).mp ui
    obtain ⟨d,db⟩ := physical_table_range read.1 tab fi ui kb
    exact seen i f d b n x fi li db nx

theorem sync_physical_raw (H : ZF V) {g w I a L W B Slots F : V}
    (hw : omega w) (ordI : ord I) (lad : ladder w a L)
    (space : SpacedLadders w a L) (bank : PhysicalWordBijections w a L W)
    (bs : RichBanks w I L B) (read : BankRead g w I B Slots F)
    (seen : ∀ i f k b n x, val F i f → lim i → val f k b → val b n x →
      ∃ j t d, rel L i n j ∧ val F j t ∧ d ∈ w ∧ val t d x) :
    ∃ U D, PhysicalTable w a L W I F U ∧ RawAddressData w I D ∧
      ∀ i R, val D i R ↔ i ∈ I ∧ SyncRow w L F U i R := by
  obtain ⟨U,tab⟩ := physical_table_exists H hw lad space bank read.1 (by
    intro i f fi
    obtain ⟨K,_,fg⟩ := read.maps_row fi
    exact ⟨K,fg⟩)
  obtain ⟨D,raw,exact'⟩ := sync_raw H hw ordI lad (tab.sync_input bs read seen)
  exact ⟨U,D,tab,raw,exact'⟩

theorem sync_successor_mask (H : ZF V) {g w I a L W B Slots F U D i j R u v k S m : V}
    (read : BankRead g w I B Slots F) (tab : PhysicalTable w a L W I F U)
    (rows : ∀ i R, val D i R ↔ i ∈ I ∧ SyncRow w L F U i R)
    (sj : succ j i) (iR : val D i R) (iu : val U i u) (jv : val U j v)
    (ks : val u k S) (km : val R k m) : MaskFor w v S m := by
  obtain ⟨_,u',iu',row'⟩ := (rows i R).mp iR
  have e := unique tab.1 iu' iu
  subst u'
  rcases row' with ⟨z,_⟩|⟨j',v',sj',jv',mask⟩|⟨l,_⟩
  · exact (z j (succMem sj)).elim
  · have ej := predEq H sj' sj
    subst j'
    have ev := unique tab.1 jv' jv
    subst v'
    obtain ⟨_,_,um⟩ := tab.maps_row read iu
    obtain ⟨_,T,kt,mT⟩ := (mask.2 k m).mp km
    exact unique um kt ks ▸ mT
  · exact (l.2 ⟨j,sj⟩).elim

theorem empty_physical_mask {w v S m : V} (mask : MaskFor w v S m)
    (z : void S) : void m := by
  intro d dm
  obtain ⟨_,x,_,xs⟩ := (mask d).mp dm
  exact z x xs

end IU4101InternalCollapse
