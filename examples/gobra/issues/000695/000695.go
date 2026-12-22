// Ported from the Gobra test regressions/issues/000695.gobra.

package issue000695

type ChannelMsgType int

const ChannelMsg1 = 42

const ChannelMsg2 ChannelMsgType = 43

func sendMsg1(channel chan ChannelMsgType) {
	channel <- ChannelMsg1
}

func sendMsg2(channel chan ChannelMsgType) {
	channel <- ChannelMsg2
}
